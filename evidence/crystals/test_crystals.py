"""Public checks for off-by-one errors, cyclic mask phase and row coverage."""
import os
import subprocess
import unittest
from itertools import chain

from crystals import Family, Pair, SIEVE, candidates, sparse_rows

class SearchTest(unittest.TestCase):
    def test_against_definition(self) -> None:
        # Use the original mean with its factor 2, independently of Vieta.
        limit=100000
        brute={Pair(a,b) for a in range(3,1+int(limit**0.5),2)
               for b in range(a,limit//a+1,2) if Pair(a,b).valid()}
        rows=chain(((f,f.upper(limit)) for f in (Family(0), Family(2))),sparse_rows(limit))
        by_row={Pair(5,7)} | {f.pair(k) for f,n in rows for k in range(f.first,n+1)}
        self.assertEqual(brute,by_row)

    def test_period_rollover_and_last_bit(self) -> None:
        # Both nonaligned endpoints, multiple chunks, a 64-aligned residue
        # period and one which is coprime to 64.
        rules=((64,{0,1,7,63}),(127,{0,15,16,17,28,99}),(9,{1,2,6,7}))
        data=''.join(''.join('1' if r in good else '0' for r in range(period))+'\n'
                     for period,good in rules)
        first=2**37+1
        last=first+2**20+387
        expected=[k for k in range(first,last+1) if all(k%m in good for m,good in rules)]
        for a,b in [(first,last),(expected[0],expected[-1]),(expected[0],expected[0])]:
            actual=subprocess.check_output([SIEVE,str(a),str(b)], input=data.encode(),
                                           env=dict(os.environ,OMP_NUM_THREADS='2'))
            self.assertEqual(list(map(int,actual.splitlines())),[k for k in expected if a<=k<=b])

    def test_known_overlap(self) -> None:
        # P2(4)=P_parabolic(2)=119. The second overlap at q=3 is between
        # consecutive rows of the repeating q=3 sequence (outside the scan).
        for left,right,k in [(Family(2),Family(0),4),(Family(3),Family(2),3)]:
            self.assertIn(k,candidates(left,right,k,k))

if __name__=='__main__':unittest.main()
