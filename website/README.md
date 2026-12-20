# Paper website

[Paper website](https://jinjia1995.github.io/full-cusp-surface/) · [Article and citations](../README.md#citation) · [Animation](../docs/animations/Cantor_Cusp_Formation.mp4)

The English article page and Chinese overview share the PDF and citation files in this repository. The reader uses vector pages generated from that PDF. Its links preserve the positions of the theorem, corollaries, equations and bibliography entries. **Back** returns to the previous reading position. **Open PDF** opens the current page in the browser’s PDF viewer. The downloadable video and sharing image come from the same files as the README.

The canonical address for the public edition on GitHub Pages is
`https://jinjia1995.github.io/full-cusp-surface/`.
The repository name in that path is case sensitive.

## Local preview

Use Python 3.10 or later with `PyMuPDF==1.26.6`. Run the commands from the repository root and choose a new output directory each time.

```sh
python3 website/build.py --out ../cusp-preview
python3 -m http.server 8000 --bind 127.0.0.1 --directory ../cusp-preview
```

Open <http://127.0.0.1:8000/>. The reader loads pages over HTTP. The default build requests no indexing and omits the sitemap. Access control for any hosted review must be enforced by the host.

## GitHub Pages

To inspect the public edition locally, run

```sh
python3 website/build.py --public --out ../cusp-pages
```

This writes local files only. The builder uses the project URL in `website/build.py` for both language pages, the sitemap and the PDF link in the citation metadata.

The [publication workflow](../.github/workflows/paper-pages.yml) runs only by manual request on `main` in the public repository. A commit or a change in repository visibility does not trigger it. After the authors approve publication and the repository is public, select **GitHub Actions** as the source in **Settings → Pages**. Under **Actions**, choose **Publish paper on GitHub Pages** and run it on `main`. Only the generated site directory is deployed.

## Manuscript versions and citations

The [version history](../paper/README.md) records the manuscript and its Lean sources at fixed commits. The reader takes its PDF from `paper/`. The builder checks its SHA-256 digest and creates the version link from `PDF_REVISION`. A change to the preferred citation leaves that link in place.

The citation block takes its title, year and reference URL from the BibTeX file. The website uses the same BibTeX, RIS and CFF files as the repository. When a public arXiv record is available for this paper, enter its abstract URL in the braced `url` field and its identifier in `eprint`. Use the date of that record and update the RIS, the preferred citation in `CITATION.cff` and the repository README together. The earlier rarefaction paper has a separate arXiv identifier.

For a new manuscript, record its PDF and corresponding proof first. Add an entry with fixed links to the version history. Update `PDF_REVISION` and `PDF_SHA256` in the builder, then check the page count and section links in both build scripts and in `website/assets/paper.js`. The current edition has 255 pages.
