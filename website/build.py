"""Build the paper website from this checkout. No network or publishing step."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import urlsplit

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
PAGES_URL = "https://jinjia1995.github.io/full-cusp-surface/"
PAPER = ROOT / "paper"
# The displayed manuscript stays pinned even if its preferred citation changes.
PDF_REVISION = "96e6b35527c33067c8cb0b96d2e5931df4d0764d"
PDF_SHA256 = "18894877cce639e595427b9f8ed34d7d67cb0c1c24a3f7f160a3f2b5bbbfdf11"
REPOSITORY = "https://github.com/JinJia1995/full-cusp-surface"
BIB = "Jia-Luo-2026.bib"
RIS = "Jia-Luo-2026.ris"

# MuPDF stores character outlines in SVG definitions and reuses them by ID.
# The reader downloads a shared dictionary, then just the visible pages.
OUTLINE = re.compile(r'<path id="(font_[^"]+)" d="([^"]+)"/>')
USE = re.compile(
    r'<use (?:data-text="[^"]*" )?xlink:href="#(font_\w+)" '
    r'transform="matrix\(([^,]+),0,0,([^,]+),([^,]+),([^)]+)\)"/>'
)


def write_json(path, data):
    path.write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False),
                    encoding="utf-8")


def destinations(doc):
    """Convert raw PDF named destinations to fractions of the displayed page."""
    import pymupdf

    result = {}
    for name, dest in doc.resolve_names().items():
        index = dest.get("page", -1)
        if not (0 <= index < len(doc) and "to" in dest):
            continue
        page = doc[index]
        # Unlike the clickable source rectangle, a named target in this PDF
        # uses the PDF origin at the bottom left (PyMuPDF 1.26.6).
        x, y = pymupdf.Point(dest["to"]) * page.transformation_matrix * page.rotation_matrix
        result[name] = (index + 1, round(x / page.rect.width, 6),
                        round(y / page.rect.height, 6))
    return result


def reader_sections(doc, targets):
    """Entry points for the homepage and the reader's abbreviated contents."""
    sections = [f"subsection.1.{i}" for i in range(1, 13) if i != 7]
    sections += [f"section.{i}" for i in range(2, 18)]
    sections += ["theorem.1.1", "appendix.A"] + [f"theorem.A.{i}" for i in range(1, 5)]
    result = {}
    for key in sections:
        n, _, top = targets[key]
        result[n] = top
    # These paragraphs have no matching numbered heading. Page 31 also
    # contains Section 1.10, so the method link needs its own destination.
    for n, heading in [(5, "Alinhac’s theory of geometric blowup"),
                       (7, "Christodoulou’s estimates for the acoustical geometry"),
                       (31, "The variation at a fixed physical point"),
                       (33, "Below the last order"), (254, "References")]:
        page = doc[n - 1]
        match, = page.search_for(heading)
        result["variation" if n == 31 else n] = round(match.y0 / page.rect.height, 6)
    return result


def render_page(page, glyphs, targets):
    local = {}

    def collect(match):
        local[match[1]] = glyphs.setdefault(match[2], len(glyphs))
        return ""

    def compact(match):
        key, xx, yy, x, y = match.groups()
        if float(xx) == -float(yy):
            return f"~{local[key]},{xx},{x},{y}~"
        return match[0]

    svg = OUTLINE.sub(collect, page.get_svg_image())
    svg = USE.sub(compact, svg)
    svg = re.sub(r'#(font_\w+)"', lambda m: f'#g{local[m[1]]}"', svg)
    svg = svg.replace("\n", "")
    if "<defs>" not in svg or any(s in svg for s in ("font_", "<script", "onload")):
        raise ValueError(f"Unexpected SVG on page {page.number + 1}. Check PyMuPDF.")

    links = []
    w, h = page.rect.width, page.rect.height
    for link in page.get_links():
        target = link.get("page", -1) + 1
        destination = []
        if 1 <= target <= len(page.parent):
            dest_page, x, y = targets[link["nameddest"]]
            if dest_page != target or not (0 <= x <= 1 and 0 <= y <= 1):
                raise ValueError(f"Invalid link destination on page {page.number + 1}")
            destination = [x, y]
        else:
            target = link.get("uri", "")
            if not target.startswith(("https://", "mailto:")):
                continue
        rect = link["from"]
        box = rect.x0 / w, rect.y0 / h, rect.width / w, rect.height / h
        links.append([target] + [round(x * 100, 3) for x in box] + destination)
    return [svg, list(dict.fromkeys(local.values())), links]


def build(stage, base, public):
    import pymupdf

    dist = stage / "dist"
    shutil.copytree(SITE / "src", stage / "src")
    shutil.copytree(SITE / "assets", dist)
    shutil.copyfile(ROOT / "CITATION.cff", dist / "CITATION.cff")
    shutil.copyfile(PAPER / BIB, dist / BIB)
    for name in ("Cantor_Cusp_Formation.mp4", "Cantor_First_Contact.png"):
        shutil.copyfile(ROOT / "docs" / "animations" / name, dist / name)
    pdfs = list(PAPER.glob("*.pdf"))
    if len(pdfs) != 1:
        raise ValueError("Expected exactly one PDF in paper/")
    if hashlib.sha256(pdfs[0].read_bytes()).hexdigest() != PDF_SHA256:
        raise ValueError("Record the new PDF revision and digest before building the reader.")
    archived_pdf = f"{REPOSITORY}/blob/{PDF_REVISION}/paper/{pdfs[0].name}"
    shutil.copyfile(pdfs[0], dist / "paper.pdf")

    command = [sys.executable, "-X", "utf8", str(stage / "src/build.py"),
               "--base", base, "--archived-pdf", archived_pdf]
    subprocess.run(command + (["--public"] if public else []), check=True)
    if (dist / RIS).read_bytes() != (PAPER / RIS).read_bytes():
        raise ValueError("The RIS file in paper/ disagrees with the BibTeX entry.")

    pages = dist / "pages"
    pages.mkdir()
    glyphs = {}
    with pymupdf.open(dist / "paper.pdf") as doc:
        if len(doc) != 255:
            raise ValueError("Check the page count and section links for this revision.")
        if doc.metadata["title"] not in (dist / BIB).read_text("utf-8"):
            raise ValueError("The PDF and BibTeX titles disagree.")
        targets = destinations(doc)
        sections = reader_sections(doc, targets)
        # Inline this tiny table so even the first jump can land immediately.
        script = dist / "paper.js"
        code = script.read_text("utf-8")
        marker = "/* PDF section positions */{}"
        if code.count(marker) != 1:
            raise ValueError("Missing reader section table")
        script.write_text(code.replace(marker, json.dumps(sections)), encoding="utf-8")
        for number, page in enumerate(doc, 1):
            write_json(pages / f"{number}.json", render_page(page, glyphs, targets))
    write_json(pages / "glyphs.json", list(glyphs))
    return dist


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="New output directory")
    parser.add_argument("--base", help="Canonical HTTPS directory, including its path prefix")
    parser.add_argument("--public", action="store_true", help="Generate the indexable GitHub Pages site locally")
    args = parser.parse_args()
    if args.out.exists() or args.out.is_symlink():
        parser.error("Choose a new output directory. Existing paths are never overwritten.")
    base = args.base or (PAGES_URL if args.public else "https://localhost/")
    url = urlsplit(base)
    if (url.scheme != "https" or not url.hostname or url.username is not None
            or url.query or url.fragment or re.search(r"[\s\\]", base)):
        parser.error("--base must be an HTTPS directory with no credentials, query or fragment")
    with tempfile.TemporaryDirectory() as temp:
        dist = build(Path(temp), base, args.public)
        shutil.copytree(dist, args.out)
    print(f"Built {args.out} ({'indexable' if args.public else 'noindex'}).")


if __name__ == "__main__":
    main()
