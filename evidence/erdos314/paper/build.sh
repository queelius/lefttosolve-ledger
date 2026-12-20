#!/bin/bash
# Rebuild the note from the defining sums and vector artwork.
set -euo pipefail
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
here=$PWD
work=$(mktemp -d "${TMPDIR:-/dev/shm}/harmonic.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p output/pdf
cp harmonic.tex draw.py "$work"
cd "$work"
python3 -B draw.py
for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error harmonic.tex > transcript.txt || {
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

pdf=PdfReader(Path('harmonic.pdf'))
assert len(pdf.pages)==len(pdf.outline)==42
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
assert 'https://doi.org/10.1112/mtk.70009' in sources
assert len(sources)>=15
print(len(pdf.pages),'pages and bookmarks,',len(sources),'distinct source links')
PY
cp harmonic.pdf "$here/output/pdf/"
cd "$here"
sha256sum output/pdf/harmonic.pdf
