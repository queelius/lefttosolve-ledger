"""Record and bracket every survivor of the longest comparison in scan80."""
import json
from dataclasses import asdict, dataclass
from pathlib import Path

from crystals import Family, candidates

@dataclass(frozen=True)
class Bracket:
    source_parameter: int
    lower_parameter: int
    lower: int
    source: int
    upper: int

def main() -> None:
    s, t = Family(3), Family(2)
    first, last = s.upper(10**70)+1, s.upper(10**80)
    print(s, first, last, t, flush=True)
    hits = candidates(s, t, first, last)
    rows = []
    for k in hits:
        value = s.pair(k).product()
        j = t.upper(value)
        rec = Bracket(k, j, t.pair(j).product(), value, t.pair(j+1).product())
        print(rec, flush=True)
        rows.append(asdict(rec))
    Path("survivors80.json").write_text(json.dumps(rows, indent=2)+"\n")
    if len(hits)!=2 or hits!=sorted(set(hits)) or any(
            t.pair(t.upper(s.pair(k).product())).product()==s.pair(k).product() for k in hits):
        raise ArithmeticError(hits)

if __name__=="__main__":
    main()
