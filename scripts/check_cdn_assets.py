#!/usr/bin/env python3
"""Validate the built site's browser-loaded assets and ArvanCloud mirror.

Run after `jekyll build` and before uploading the Pages artifact:

    python3 scripts/check_cdn_assets.py --site-dir _site/blog

Checks performed:
  1. No reference to well-known public CDNs (jsDelivr, Google Fonts, cdnjs,
     unpkg, BootstrapCDN, Font Awesome Kit, jQuery CDN) in generated files.
  2. Every external asset referenced by HTML/CSS comes from lib.arvancloud.ir
     (the Iranian mirror). Unapproved external asset hosts fail the check.
  3. Every referenced ArvanCloud URL returns HTTP 200 with a browser-safe MIME
     type: CSS must be text/css, JS must be a JavaScript MIME type, and web
     fonts must be real WOFF2/WOFF/TTF/OTF files served with CORS enabled.
     CSS files are parsed recursively so Font Awesome webfonts and Lato font
     binaries are validated too.
  4. Every local asset referenced by HTML/CSS exists in the built site.

Transient mirror failures are retried with backoff before failing the build.
Exit status is 0 on success, 1 when any check fails.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import html
import html.parser
import http.client
import posixpath
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ALLOWED_EXTERNAL_HOSTS = {"lib.arvancloud.ir"}
FAKE_LOCAL_ORIGIN = "https://local.invalid"
USER_AGENT = "Mozilla/5.0 (compatible; blog-cdn-check/1.0)"

FORBIDDEN_HOSTS = [
    r"cdn\.jsdelivr\.net",
    r"fastly\.jsdelivr\.net",
    r"cdnjs\.cloudflare\.com",
    r"unpkg\.com",
    r"fonts\.googleapis\.com",
    r"fonts\.gstatic\.com",
    r"stackpath\.bootstrapcdn\.com",
    r"maxcdn\.bootstrapcdn\.com",
    r"use\.fontawesome\.com",
    r"kit\.fontawesome\.com",
    r"code\.jquery\.com",
]
FORBIDDEN_RE = re.compile(
    r"(?<![A-Za-z0-9.-])(?:" + "|".join(FORBIDDEN_HOSTS) + r")(?![A-Za-z0-9.-])",
    re.IGNORECASE,
)

SCAN_SUFFIXES = {".html", ".htm", ".css", ".js", ".json", ".xml", ".webmanifest", ".txt", ".svg"}

CSS_URL_RE = re.compile(
    r"""url\(\s*(?:"([^"]*)"|'([^']*)'|([^)'"\s]+))\s*\)""", re.IGNORECASE
)
CSS_IMPORT_RE = re.compile(r"""@import\s+(?:"([^"]+)"|'([^']+)')""", re.IGNORECASE)
CSS_COMMENT_RE = re.compile(r"/\*.*?\*/", re.DOTALL)

ASSET_LINK_RELS = {
    "stylesheet",
    "preload",
    "icon",
    "apple-touch-icon",
    "apple-touch-icon-precomposed",
    "mask-icon",
    "manifest",
    "modulepreload",
}
HINT_LINK_RELS = {"preconnect", "dns-prefetch"}

FONT_MIMES = {
    "font/woff2",
    "font/woff",
    "font/ttf",
    "font/otf",
    "application/font-woff",
    "application/x-font-woff",
    "application/x-font-ttf",
    "application/x-font-opentype",
    # ArvanCloud serves some font binaries with this generic type. The body is
    # accepted only when the font magic bytes and CORS header are both valid.
    "binary/octet-stream",
    "application/octet-stream",
}
FONT_MAGIC = {
    "woff2": (b"wOF2",),
    "woff": (b"wOFF",),
    "ttf": (b"\x00\x01\x00\x00", b"true", b"OTTO"),
    "otf": (b"OTTO",),
}
IMAGE_MIMES = {
    "png": {"image/png"},
    "jpg": {"image/jpeg"},
    "jpeg": {"image/jpeg"},
    "gif": {"image/gif"},
    "webp": {"image/webp"},
    "avif": {"image/avif"},
    "svg": {"image/svg+xml"},
    "ico": {"image/x-icon", "image/vnd.microsoft.icon"},
}


def load_config(repo_root: Path) -> tuple[str, str]:
    """Return (site_url, baseurl) from _config.yml using a small line parser."""
    url = ""
    baseurl = ""
    config = repo_root / "_config.yml"
    if not config.is_file():
        return url, baseurl
    text = config.read_text(encoding="utf-8", errors="replace")
    m = re.search(r'^url:\s*["\']?([^"\'\s#]+)', text, re.MULTILINE)
    if m and m.group(1) != "":
        url = m.group(1).rstrip("/")
    m = re.search(r'^baseurl:\s*["\']?([^"\'\s#]*)', text, re.MULTILINE)
    if m and m.group(1) != "":
        baseurl = m.group(1).rstrip("/")
    if baseurl and not baseurl.startswith("/"):
        baseurl = "/" + baseurl
    return url, baseurl


def clean_ref(ref: str) -> str:
    ref = html.unescape(ref).strip()
    if not ref or ref.startswith(("#", "data:", "blob:", "about:", "javascript:", "mailto:", "tel:")):
        return ""
    return ref


def css_refs(css_text: str, base_url: str) -> list[str]:
    """Extract absolute http(s) URLs referenced by url(...) and @import in CSS."""
    text = CSS_COMMENT_RE.sub("", css_text)
    refs: list[str] = []
    for match in CSS_URL_RE.finditer(text):
        raw = match.group(1) if match.group(1) is not None else (
            match.group(2) if match.group(2) is not None else match.group(3)
        )
        raw = clean_ref(raw or "")
        if raw:
            refs.append(urllib.parse.urljoin(base_url, raw))
    for match in CSS_IMPORT_RE.finditer(text):
        raw = clean_ref(match.group(1) or match.group(2) or "")
        if raw:
            refs.append(urllib.parse.urljoin(base_url, raw))
    return refs


def parse_srcset(value: str) -> list[str]:
    out: list[str] = []
    for part in value.split(","):
        url = part.strip().split()[0] if part.strip() else ""
        url = clean_ref(url)
        if url:
            out.append(url)
    return out


class AssetHTMLParser(html.parser.HTMLParser):
    """Collect asset URLs from HTML without treating page links as assets."""

    def __init__(self, page_url: str):
        super().__init__(convert_charrefs=True)
        self.page_url = page_url
        self.refs: list[str] = []
        self.hints: list[str] = []
        self._in_style = False
        self._style_parts: list[str] = []

    def _resolve(self, raw: str) -> None:
        raw = clean_ref(raw)
        if raw:
            self.refs.append(urllib.parse.urljoin(self.page_url, raw))

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag = tag.lower()
        attr = {k.lower(): (v or "") for k, v in attrs}
        if tag == "link":
            rels = set(attr.get("rel", "").lower().split())
            href = attr.get("href", "")
            if rels & ASSET_LINK_RELS:
                self._resolve(href)
                for candidate in parse_srcset(attr.get("imagesrcset", "")):
                    self._resolve(candidate)
            elif rels & HINT_LINK_RELS:
                raw = clean_ref(href)
                if raw:
                    self.hints.append(urllib.parse.urljoin(self.page_url, raw))
        elif tag == "script":
            self._resolve(attr.get("src", ""))
        elif tag in ("img", "source"):
            self._resolve(attr.get("src", ""))
            for candidate in parse_srcset(attr.get("srcset", "")):
                self._resolve(candidate)
        elif tag == "video":
            self._resolve(attr.get("src", ""))
            self._resolve(attr.get("poster", ""))
        elif tag in ("audio", "track", "embed"):
            self._resolve(attr.get("src", ""))
        elif tag == "input" and attr.get("type", "").lower() == "image":
            self._resolve(attr.get("src", ""))
        elif tag == "style":
            self._in_style = True
            self._style_parts = []
        style_attr = attr.get("style", "")
        if style_attr:
            for ref in css_refs(style_attr, self.page_url):
                self.refs.append(ref)

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag: str) -> None:
        if tag.lower() == "style" and self._in_style:
            self._in_style = False
            for ref in css_refs("".join(self._style_parts), self.page_url):
                self.refs.append(ref)
            self._style_parts = []

    def handle_data(self, data: str) -> None:
        if self._in_style:
            self._style_parts.append(data)


class RawResponse:
    __slots__ = ("status", "content_type", "body", "final_url", "cors", "error", "attempts")

    def __init__(self) -> None:
        self.status: int | None = None
        self.content_type = ""
        self.body = b""
        self.final_url = ""
        self.cors = ""
        self.error = ""
        self.attempts = 0


def fetch_raw(url: str, timeout: float, retries: int) -> RawResponse:
    last_error = ""
    for attempt in range(1, retries + 1):
        out = RawResponse()
        out.attempts = attempt
        try:
            request = urllib.request.Request(
                url,
                headers={
                    "User-Agent": USER_AGENT,
                    "Accept": "*/*",
                    "Accept-Encoding": "identity",
                },
            )
            with urllib.request.urlopen(request, timeout=timeout) as response:
                out.status = response.status
                out.final_url = response.geturl()
                out.content_type = (response.headers.get("Content-Type") or "").split(";")[0].strip().lower()
                out.cors = (response.headers.get("Access-Control-Allow-Origin") or "").strip()
                out.body = response.read()
            if out.status != 200:
                last_error = f"HTTP {out.status}"
            else:
                return out
        except urllib.error.HTTPError as exc:
            last_error = f"HTTP {exc.code}"
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError, http.client.HTTPException, ValueError) as exc:
            last_error = f"{type(exc).__name__}: {exc}"
        if attempt < retries:
            time.sleep(min(1.5 * attempt, 5.0))
    out = RawResponse()
    out.error = f"{last_error} (after {retries} attempts)"
    out.attempts = retries
    return out


def extension_of(url: str) -> str:
    path = urllib.parse.urlsplit(url).path
    name = posixpath.basename(path).lower()
    if "." not in name:
        return ""
    return name.rsplit(".", 1)[1]


def validate_response(url: str, raw: RawResponse, own_origin: str) -> list[str]:
    errors: list[str] = []
    if raw.error:
        return [raw.error]
    if raw.status != 200:
        return [f"HTTP {raw.status}"]
    final = urllib.parse.urlsplit(raw.final_url or url)
    host = (final.hostname or "").lower()
    if host not in ALLOWED_EXTERNAL_HOSTS and not (own_origin and raw.final_url.startswith(own_origin + "/")):
        errors.append(f"redirected to unexpected host {host or final.netloc}")
    ext = extension_of(url)
    ctype = raw.content_type
    body = raw.body
    if ext == "css":
        if ctype != "text/css":
            errors.append(f"stylesheet served as {ctype or 'unknown MIME'} (browser requires text/css)")
    elif ext in ("js", "mjs"):
        js_ok = "javascript" in ctype or ctype in ("application/ecmascript", "text/ecmascript")
        if not js_ok:
            errors.append(f"script served as {ctype or 'unknown MIME'} (browser requires a JavaScript MIME type)")
    elif ext in FONT_MAGIC:
        if ctype not in FONT_MIMES:
            errors.append(f"font served as {ctype or 'unknown MIME'}")
        if not body.startswith(FONT_MAGIC[ext]):
            errors.append(f"body does not have {ext.upper()} magic bytes (starts with {body[:4]!r})")
        if not raw.cors:
            errors.append("font response lacks Access-Control-Allow-Origin (needed for cross-origin @font-face)")
        elif raw.cors != "*" and not (own_origin and raw.cors == own_origin):
            errors.append(f"font response has unexpected Access-Control-Allow-Origin: {raw.cors}")
    elif ext in IMAGE_MIMES:
        if ctype not in IMAGE_MIMES[ext]:
            errors.append(f"image served as {ctype or 'unknown MIME'}")
    elif ext == "json":
        if not ("json" in ctype):
            errors.append(f"JSON served as {ctype or 'unknown MIME'}")
    elif ext == "webmanifest":
        if ctype not in ("application/manifest+json", "application/json"):
            errors.append(f"web manifest served as {ctype or 'unknown MIME'}")
    elif ext == "xml":
        if ctype not in ("application/xml", "text/xml"):
            errors.append(f"XML served as {ctype or 'unknown MIME'}")
    if not errors and ext == "css" and b"<html" in body[:512].lower():
        errors.append("CSS response looks like an HTML error page")
    return errors


class AssetCollector:
    def __init__(self, site_dir: Path, baseurl: str, own_host: str, own_origin: str):
        self.site_dir = site_dir.resolve()
        self.baseurl = baseurl
        self.own_host = own_host.lower()
        self.own_origin = own_origin.rstrip("/")
        self.local_queue: collections.deque[str] = collections.deque()
        self.local_seen: set[str] = set()
        self.local_scanned_css: set[str] = set()
        self.remote_seen: set[str] = set()
        self.unapproved: dict[str, str] = {}
        self.missing_local: set[str] = set()
        self.referenced_local: set[str] = set()

    def local_rel(self, path: str) -> str | None:
        path = urllib.parse.unquote(path)
        base = self.baseurl.rstrip("/")
        if base and (path == base or path.startswith(base + "/")):
            path = path[len(base):]
        path = path.lstrip("/")
        norm = posixpath.normpath(path)
        if not norm or norm == "." or norm == ".." or norm.startswith("../"):
            return None
        return norm

    def add_url(self, absolute_url: str, source: str) -> None:
        parts = urllib.parse.urlsplit(absolute_url)
        if parts.scheme not in ("http", "https"):
            return
        host = (parts.hostname or "").lower()
        if host == "local.invalid" or (self.own_host and host == self.own_host):
            rel = self.local_rel(parts.path)
            if rel and rel not in self.local_seen:
                self.local_seen.add(rel)
                self.local_queue.append(rel)
            return
        if host in ALLOWED_EXTERNAL_HOSTS:
            clean = urllib.parse.urlunsplit((parts.scheme, parts.netloc.lower(), parts.path, parts.query, ""))
            self.remote_seen.add(clean)
            return
        self.unapproved.setdefault(absolute_url, source)

    def scan_html(self) -> None:
        for path in sorted(self.site_dir.rglob("*.html")) + sorted(self.site_dir.rglob("*.htm")):
            rel = path.relative_to(self.site_dir).as_posix()
            page_url = urllib.parse.urljoin(
                FAKE_LOCAL_ORIGIN + "/", (self.baseurl + "/" + rel).lstrip("/")
            )
            parser = AssetHTMLParser(page_url)
            try:
                parser.feed(path.read_text(encoding="utf-8", errors="replace"))
            except Exception as exc:  # malformed HTML should fail clearly
                raise SystemExit(f"Failed to parse {rel}: {exc}") from exc
            for ref in parser.refs:
                self.add_url(ref, rel)
            for hint in parser.hints:
                hp = urllib.parse.urlsplit(hint)
                if hp.scheme in ("http", "https"):
                    host = (hp.hostname or "").lower()
                    if host not in ALLOWED_EXTERNAL_HOSTS and host not in ("local.invalid", self.own_host):
                        self.unapproved.setdefault(hint, rel + " (resource hint)")

    def drain_local(self) -> None:
        while self.local_queue:
            rel = self.local_queue.popleft()
            self.referenced_local.add(rel)
            path = (self.site_dir / rel).resolve()
            try:
                path.relative_to(self.site_dir)
            except ValueError:
                self.missing_local.add(rel)
                continue
            if not path.is_file():
                self.missing_local.add(rel)
                continue
            if rel.lower().endswith(".css") and rel not in self.local_scanned_css:
                self.local_scanned_css.add(rel)
                text = path.read_text(encoding="utf-8", errors="replace")
                css_base = FAKE_LOCAL_ORIGIN + "/" + (self.baseurl + "/" + rel).lstrip("/")
                for ref in css_refs(text, css_base):
                    self.add_url(ref, rel)

    def scan_forbidden(self) -> list[str]:
        findings: list[str] = []
        scanned = 0
        for path in sorted(self.site_dir.rglob("*")):
            if not path.is_file() or path.suffix.lower() not in SCAN_SUFFIXES:
                continue
            scanned += 1
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for match in FORBIDDEN_RE.finditer(text):
                rel = path.relative_to(self.site_dir).as_posix()
                findings.append(f"forbidden CDN reference in {rel}: {match.group(0)}")
        self.files_scanned = scanned
        return findings


def main() -> int:
    default_repo = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--site-dir", required=True, help="Built site root (e.g. _site/blog)")
    parser.add_argument("--config", default=str(default_repo / "_config.yml"), help="Path to _config.yml")
    parser.add_argument("--timeout", type=float, default=20.0, help="Per-request timeout in seconds (default: 20)")
    parser.add_argument("--retries", type=int, default=4, help="Attempts per URL (default: 4)")
    parser.add_argument("--jobs", type=int, default=8, help="Concurrent requests (default: 8)")
    parser.add_argument("--quiet", action="store_true", help="Only print failures and summary")
    args = parser.parse_args()

    site_dir = Path(args.site_dir)
    if not site_dir.is_dir():
        print(f"ERROR: site directory does not exist: {site_dir}", file=sys.stderr)
        return 1
    site_url, baseurl = load_config(Path(args.config).resolve().parent)
    own_host = urllib.parse.urlsplit(site_url).hostname or ""
    own_origin = site_url

    collector = AssetCollector(site_dir, baseurl, own_host, own_origin)
    collector.scan_html()

    failures: list[str] = []
    forbidden = collector.scan_forbidden()
    failures.extend(forbidden)
    remote_checked: dict[str, tuple[list[str], RawResponse]] = {}

    def fetch_and_validate(url: str) -> tuple[str, RawResponse, list[str]]:
        raw = fetch_raw(url, args.timeout, args.retries)
        errors = validate_response(url, raw, own_origin)
        return url, raw, errors

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        while True:
            collector.drain_local()
            pending = sorted(collector.remote_seen - set(remote_checked))
            if not pending:
                break
            results = list(pool.map(fetch_and_validate, pending))
            for url, raw, errors in results:
                remote_checked[url] = (errors, raw)
                if not errors and extension_of(url) == "css" and raw.body:
                    final_base = raw.final_url or url
                    text = raw.body.decode("utf-8", errors="replace")
                    for ref in css_refs(text, final_base):
                        collector.add_url(ref, url)

    # Any local asset discovered while parsing a remote CSS file is handled now.
    collector.drain_local()

    if collector.missing_local:
        failures.extend(f"missing local asset: {rel}" for rel in sorted(collector.missing_local))
    for url, source in sorted(collector.unapproved.items()):
        failures.append(f"unapproved external asset host: {url} (referenced by {source})")
    for url in sorted(remote_checked):
        errors, _raw = remote_checked[url]
        if errors:
            failures.append(f"ArvanCloud asset failed: {url}: {'; '.join(errors)}")

    if not args.quiet:
        for url in sorted(remote_checked):
            errors, raw = remote_checked[url]
            if not errors:
                print(f"OK   {raw.status} {raw.content_type:24s} {len(raw.body):>8d} B  {url}")
        for url in sorted(collector.remote_seen - set(remote_checked)):
            print(f"CHECK {url}")

    print()
    print(f"Site directory:         {site_dir}")
    print(f"ArvanCloud assets:      {len(remote_checked)} checked")
    print(f"Local assets:           {len(collector.referenced_local)} checked")
    print(f"Generated files scanned:{collector.files_scanned:>4d} (forbidden-CDN scan)")
    if failures:
        print(f"\nFAILED: {len(failures)} issue(s) found:")
        for failure in failures:
            print(f"  - {failure}")
        return 1
    print("\nPASS: all CDN assets use the ArvanCloud mirror with browser-safe MIME types,")
    print("      all local assets exist, and no legacy public CDN references were found.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
