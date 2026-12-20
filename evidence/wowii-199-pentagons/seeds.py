"""All neighborhoods on an induced pentagon needed for the two initial cases."""
from collections.abc import Iterator
from dataclasses import dataclass
from enum import IntEnum
from itertools import combinations_with_replacement


class Case(IntEnum):
    MISSED = 0
    DOMINATING = 1


@dataclass(frozen=True, order=True)
class Seed:
    k: int
    case: Case
    rows: tuple[int, ...]

    @property
    def intersection(self) -> int:
        """Number of vertices of the independent set on the pentagon, or -1."""
        return self.k + 2 - len(self.rows) if self.case is Case.DOMINATING else -1

    @property
    def key(self) -> str:
        return ".".join(map(str, self.rows))

    def orbit(self) -> set["Seed"]:
        """Only quotient the missed case, whose cycle is unmarked."""
        if self.case is Case.DOMINATING:
            return {self}
        images = set()
        for origin in range(5):
            for step in (1, -1):
                permutation = tuple(1 << ((origin + step * i) % 5) for i in range(5))
                rows = tuple(sorted(32 + sum(permutation[i] for i in range(5) if m >> i & 1)
                                    for m in self.rows[1:]))
                images.add(Seed(self.k, self.case, (0, *rows)))
        return images


def all_seeds(k: int) -> Iterator[Seed]:
    # 0..4 are in cyclic order. Each row represents only earlier vertices.
    contacts = [m for m in range(32)
                if all(not (m >> i & 1 and m >> ((i+1) % 5) & 1) for i in range(5))]
    for marks in combinations_with_replacement(contacts, k):
        if any(marks):
            yield Seed(k, Case.MISSED, (0, *(32 + m for m in marks)))
    for j, intersection in enumerate((0, 1, 5)):
        possible = [m for m in contacts if m and not m & intersection]
        for marks in combinations_with_replacement(possible, k + 2 - j):
            yield Seed(k, Case.DOMINATING, marks)


if __name__ == "__main__":
    for degree in (5, 6, 7):
        for seed in all_seeds(degree):
            print(degree, int(seed.case), *seed.rows)
