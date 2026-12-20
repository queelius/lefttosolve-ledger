"""Compare both independent runs, including the pentagon symmetry quotient."""
import csv
import sys
from collections import Counter
from dataclasses import dataclass
from enum import Enum
from math import comb
from pathlib import Path

from seeds import Case, Seed, all_seeds


class Method(Enum):
    ORDERED = "results.csv"
    FOREST = "cycles.csv"


@dataclass(frozen=True)
class Entry:
    seed: Seed
    states: int
    vertices: int
    calls: int


def read(method: Method) -> list[Entry]:
    results = []
    with Path(method.value).open(newline="", encoding="ascii") as stream:
        for row in csv.DictReader(stream):
            seed = Seed(int(row["k"]), Case(int(row["dominating"])),
                        tuple(map(int, row["rows"].split("."))))
            if method is Method.ORDERED:
                calls = int(row["tests"])
                if not 0 <= int(row["trees"]) <= calls:
                    raise ValueError(seed)
            else:
                if int(row["round"]) <= 0:
                    raise ValueError(seed)
                calls = int(row["checks"])
            entry = Entry(seed, int(row["states"]), int(row["vertices"]), calls)
            if not (0 <= entry.states and 5 + len(seed.rows) <= entry.vertices <= 31):
                raise ValueError(seed)
            results.append(entry)
    return results


def check_coverage(ordered: list[Entry], forest: list[Entry]) -> None:
    direct = Counter(record.seed for record in ordered)
    expanded = Counter(image for record in forest for image in record.seed.orbit())
    if not direct or direct != expanded or any(n != 1 for n in direct.values()):
        raise ValueError("The two seed sets differ, contain repetitions or are empty")
    for item in forest:
        if item.seed != min(item.seed.orbit()):
            raise ValueError(item.seed)


def report() -> None:
    ordered = read(Method.ORDERED)
    forest = read(Method.FOREST)
    check_coverage(ordered, forest)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("k", "intersection", "seeds", "survivors", "representatives",
                     "ordered_states", "forest_states", "ordered_max", "forest_max"))
    for k in (5, 6, 7):
        seeds = set(all_seeds(k))
        if any(r.seed not in seeds for r in ordered if r.seed.k == k):
            raise ValueError(k)
        # Respectively 11 masks (omit the all-zero list), 10 nonzero,
        # 7 avoiding vertex 0, and 5 avoiding both 0 and 2.
        for j, count in enumerate((comb(k+10, k)-1, comb(k+11, k+2),
                                   comb(k+7, k+1), comb(k+4, k)), -1):
            block = {s for s in seeds if s.intersection == j}
            if len(block) != count:
                raise ValueError((k, j, len(block), count))
            first = [a for a in ordered if a.seed in block]
            second = [a for a in forest if a.seed in block]
            writer.writerow((k, j, count, len(first), len(second),
                             sum(a.states for a in first), sum(a.states for a in second),
                             max((a.vertices for a in first), default=0),
                             max((a.vertices for a in second), default=0)))


if __name__ == "__main__":
    report()
