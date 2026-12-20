"""Public checks for the CRT wheel executable built as row_sieve."""
from math import prod
import os
import subprocess
import unittest

from crystals import SIEVE


class WheelTest(unittest.TestCase):
    def test_crt_coverage(self) -> None:
        # The short case has projected powers, an even period and many
        # wheel classes. The long case forces a >32-bit wheel through a
        # single class per prime. Both plant the last representable value.
        high=2**64-1
        primes=(7,29,47,5,23,43,11,31,17)
        stride=prod(primes)
        for sparse in (False, True):
            low=high-(stride*41025+16 if sparse else 2**21+397)
            periods=primes if sparse else (27,25,7,16)
            rules=[(p,{high%p} if sparse else {high%p,low%p,0,1})
                   for p in periods]
            for p in (101,103,107,109,113,127,131,137):
                rules.append((p,{high%p,low%p} | {j for j in range(p) if j%5}))
            data=b''.join(bytes(49 if i in good else 48 for i in range(m))+b'\n'
                          for m,good in rules)
            source=range(high,low-1,-(stride if sparse else 1))
            expected=sorted(k for k in source if all(k%m in good for m,good in rules))

            def solve(*parts:int)->list[int]:
                raw=subprocess.check_output([SIEVE,str(low),str(high),*map(str,parts)],
                                            input=data,env=dict(os.environ,OMP_NUM_THREADS='2'))
                return list(map(int,raw.splitlines()))

            self.assertEqual(solve(),expected)
            self.assertEqual(sorted(x for i in range(3) for x in solve(i,3)),expected)
