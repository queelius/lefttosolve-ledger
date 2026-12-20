#!/bin/bash
# Run from this directory with bash build.sh. Intermediate files stay in RAM.
set -euo pipefail
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
root=$(pwd)
tmp=$(mktemp -d "${TMPDIR:-/dev/shm}/pentagon-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir -p output/pdf
cp pentagons.tex draw.py "$tmp"
cd "$tmp"
python3 draw.py
for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error pentagons.tex > transcript.txt || {
        tail -n40 transcript.txt >&2
        exit 1
    }
done
if grep -E '^!|Overfull|^LaTeX Warning' transcript.txt; then
    exit 1
fi
python3 - <<'PY'
from pathlib import Path
from pypdf import PdfReader
from urllib.parse import urlparse

pdf = PdfReader(Path("pentagons.pdf"))
assert len(pdf.pages) == len(pdf.outline) == 14
assert pdf.metadata.author == "Alexander Richard Towell"
locations = set()
for page in pdf.pages:
    assert page.extract_text().strip()
    for ref in page.get("/Annots", []):
        uri = ref.get_object().get("/A", {}).get("/URI")
        if uri:
            link = urlparse(uri)
            assert link.scheme == "https" and link.hostname
            locations.add(link)
assert len(locations) >= 15
print(len(pdf.pages), "pages,", len(locations), "distinct source links")
PY
cp pentagons.pdf "$root/output/pdf/pentagons.pdf"
cd "$root"
sha256sum output/pdf/pentagons.pdf
