"""Build the optional Lean certificates from audited shard outputs."""

from __future__ import annotations
import argparse
import csv
from dataclasses import dataclass
from math import prod
from pathlib import Path
from typing import Sequence

from sympy import factorint, isprime, primitive_root

from audit import Candidate, Part, PRIMES, POWERS, audit


class UnexpectedSurvivor(ArithmeticError):
    """A mask or factorization does not have the expected single success."""


@dataclass(frozen=True)
class Witness:
    n: int
    k: int
    primes: tuple[int, ...]
    squares: tuple[int, ...]

    @classmethod
    def verify(cls, candidate: Candidate) -> Witness:
        n, k = candidate.n, candidate.missing()
        if k is None:
            raise UnexpectedSurvivor(candidate)
        remainder = n - (1 << k)
        factors = tuple(sorted(map(int, factorint(remainder))))
        if prod(factors) != remainder or not factors:
            raise UnexpectedSurvivor((candidate, factors))
        squares = tuple(next((p for p in PRIMES[1:] if (n-(1<<i)) % (p*p)==0),0)
                        for i in range(1,POWERS+1))
        if tuple(i for i,p in enumerate(squares,1) if p==0)!=(k,):
            raise UnexpectedSurvivor((candidate,squares))
        return cls(n,k,factors,squares)


class Writer:
    def __init__(self) -> None:
        self.seen: set[int] = set()
        self.parts: list[str] = [Path(__file__).with_name("header").read_text().rstrip()]

    def add(self, line: str) -> None:
        self.parts.append(line)

    def prime(self, p: int) -> str:
        name = f'p{p}'
        if p in self.seen:
            return name
        if not isprime(p):
            raise UnexpectedSurvivor(p)
        self.seen.add(p)
        if p <= 1000:
            self.add(f'\nprivate theorem {name} : Nat.Prime {p} := by norm_num')
            return name
        fs = sorted(int(q) for q,k in factorint(p-1).items() for _ in range(k))
        proof = 'no_primes'
        for q in reversed(fs):
            proof = f'(cons_prime {self.prime(q)} {proof})'
        self.add(f'\nprivate theorem {name} : Nat.Prime {p} := by')
        self.add(f'  apply certificate {p} {primitive_root(p)} {p.bit_length()} {fs}')
        self.add(f'  · exact {proof}')
        self.add('  · decide\n  · decide\n  · decide +kernel\n  · decide +kernel')
        return name

    def emit(self, w: Witness) -> None:
        for p in w.primes:
            self.prime(p)
        self.add(f'\ntheorem case{w.n} : Unique {w.n} {w.k} := by')
        self.add(f'  refine certify _ _ !{list(w.squares)} (by decide) ?_ (by decide +kernel)')
        self.add(f'  change Squarefree ({prod(w.primes)} : ℕ)')
        for i,p in enumerate(w.primes[:-1]):
            left = prod(w.primes[i:])
            right = prod(w.primes[i+1:])
            self.add(f'  rw [show ({left} : ℕ) = {p} * {right} from rfl]')
            self.add(f'  refine (Nat.squarefree_mul (m := {p}) (n := {right}) (by decide +kernel)).2')
            self.add(f'    ⟨square_free_of_prime p{p},?_⟩')
        self.add(f'  exact square_free_of_prime p{w.primes[-1]}')

    def program(self, values: Sequence[Witness]) -> str:
        for w in values:
            self.emit(w)
        self.add('\ndef survivors : List (ℕ × ℕ) :=\n  [' +
                 ',\n   '.join(f'({w.n},{w.k})' for w in values)+']')
        self.add('\ntheorem all_resolved : ∀ t ∈ survivors, Unique t.1 t.2 := by')
        self.add('  unfold survivors')
        for w in values:
            self.add(f'  refine check_cases case{w.n} ?_')
        self.add('  simp')
        tight = min((w.n for w in values if w.k == POWERS and w.n%4 == 1), default=None)
        if tight is None:
            raise UnexpectedSurvivor('no control for exponent zero')
        self.add(f'''
/-- The exponent 16 is necessary on some input even if 2^0 is allowed.
The witness was previously reported for A377587(15) by Leibrand. -/
theorem attains_sixteen :
    ∃ n : ℕ, n % 2 = 1 ∧ 2^16 < n ∧ n < 2^64 ∧ Squarefree (n - 2^16) ∧
      ∀ k : ℕ, k < 16 → ¬Squarefree (n - 2^k) := by
  obtain ⟨odd,lo,hi,_,_,sf,only⟩ := case{tight}
  refine ⟨{tight},odd,lo,hi,sf,?_⟩
  intro k hk h
  by_cases hz : k = 0
  · subst k
    have one : IsUnit (2 : ℕ) := h 2 (by decide +kernel)
    exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp one)
  · have equal := only k (by omega) (by omega) h
    omega''')
        self.add('\nend PowerRemainders.Candidates')
        self.add('\n#print axioms PowerRemainders.Candidates.all_resolved')
        self.add('#print axioms PowerRemainders.Candidates.attains_sixteen')
        return '\n'.join(self.parts)+'\n'


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stats',type=Path)
    parser.add_argument('moments',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--part',type=Part,action='append')
    args=parser.parse_args()
    reports = {p:audit(args.stats,p,args.moments/f'{p.value}.csv')
               for p in args.part or list(Part)}
    hits = sorted({c for report in reports.values() for c in report.hits})
    values = [Witness.verify(c) for c in hits]
    if not values or len({w.n for w in values})!=len(values):
        raise UnexpectedSurvivor(hits)
    src = Writer().program(values)
    args.output.mkdir(exist_ok=True)
    (args.output/'Candidates.lean').write_text(src)
    with (args.output/'candidates.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['n','k','prime_factors_of_remainder','square_divisors_by_position',
                      *(p.value for p in reports)])
        for c,w in zip(hits,values,strict=True):
            out.writerow([w.n,w.k,' '.join(map(str,w.primes)),' '.join(map(str,w.squares)),
                          *(report.hits[c] for report in reports.values())])
    print(len(hits),'distinct candidates',len(src),'Lean characters')


if __name__ == '__main__':
    main()
