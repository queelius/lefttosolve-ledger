#!/bin/bash
# Full replay, including a matching-group failure control.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 generate.py | cmp certificate.json -
python3 check.py
python3 lean_data.py
python3 witness.py | cmp witness.csv -
python3 - <<'PY'
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check import Invalid, load

# Keep all pairs and the cycle intact. Move one pair into a group where
# a second matched edge has no cross edge to it.
data = json.loads(Path("certificate.json").read_text())
first, second, *_ = data["matching_groups"]
second.append(first.pop(0))
with TemporaryDirectory() as work:
    path = Path(work) / "broken.json"
    path.write_text(json.dumps(data))
    try:
        load(path)
    except Invalid:
        pass
    else:
        raise ValueError("accepted an incompatible matching group")
print("Verified the witnesses and rejected the invalid matching group.")
PY
python3 maxima.py | cmp maxima.json -
python3 packing.py | cmp packing.json -
python3 projective.py | cmp projective.csv -
python3 edits.py | cmp edits.csv -
case "${1:-quick}" in
    quick)
        python3 margins.py | cmp <(head -n8 margins.csv) -
        ;;
    full)
        work=$(mktemp -d)
        trap 'rm -rf -- "$work"' EXIT
        python3 margins.py --end 14 | cmp margins.csv -
        g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror regular.cpp -o "$work/regular"
        "$work/regular" | cmp regular.csv -
        python3 third.py | cmp third.csv -
        g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror supports.cpp -o "$work/supports"
        python3 check.py --neighborhoods | "$work/supports" >"$work/supports.csv"
        python3 third.py --detail | cmp "$work/supports.csv" -
        g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -Werror audit.cpp -o "$work/audit"
        python3 check.py --neighborhoods | "$work/audit" >"$work/census.csv"
        cmp census.csv "$work/census.csv"
        echo "Reproduced the independent set counts, covers and lifted tree counts."
        ;;
    *) exit 2 ;;
esac
