#!/bin/bash
# Rebuild the note from the verified tables and vector artwork.
set -euo pipefail
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
here=$PWD
work=$(mktemp -d "${TMPDIR:-/dev/shm}/squarefree-waits.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p output/pdf
study=$here/../erdos11-a377587
cp squarefree-waits.tex draw.py paperdata.py ../erdos11-a377587/density/densities.csv \
    ../erdos11-tail/variance/fluctuations.csv \
    ../erdos11-a377587/density/probabilities.csv ../erdos11-tail/modes/levels.csv "$work"
cd "$work"
export PYTHONPATH="$study/density:$study/lower/high:$study/lower/small"
python3 -B paperdata.py "$study"
python3 -B draw.py
for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error squarefree-waits.tex > transcript.txt || {
        tail -n 45 transcript.txt >&2
        exit 1
    }
done
if grep -E '^!|Overfull|^LaTeX Warning|^Package hyperref Warning' transcript.txt; then
    exit 1
fi
python3 -B - <<'PY'
from pathlib import Path
from pypdf import PdfReader
from urllib.parse import urlparse

pdf=PdfReader(Path('squarefree-waits.pdf'))
assert len(pdf.pages)==len(pdf.outline)==54
assert pdf.metadata.author=='Alexander Richard Towell'
sources=set()
for i,(page,outline) in enumerate(zip(pdf.pages,pdf.outline,strict=True)):
    assert pdf.get_destination_page_number(outline)==i
    assert page.extract_text().strip()
    for ref in page.get('/Annots',[]):
        action=ref.get_object().get('/A',{})
        if '/D' in action:
            assert action['/D'] in pdf.named_destinations
        uri=action.get('/URI')
        if uri:
            loc=urlparse(uri)
            assert loc.scheme=='https' and loc.hostname
            sources.add(uri)
assert 'https://doi.org/10.5281/zenodo.25440462' in sources
assert len(sources)>=27
print(len(pdf.pages),'pages and bookmarks,',len(sources),'distinct source links')
PY
cp squarefree-waits.pdf "$here/output/pdf/"
cd "$here"
sha256sum output/pdf/squarefree-waits.pdf
