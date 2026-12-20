"""End-to-end check for the external certificate generator."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class CertificateTest(unittest.TestCase):
    def test_generated_fragment_matches_proof(self) -> None:
        proof = HERE / 'Proof.lean'
        if not proof.is_file():
            proof, = (HERE.parents[1] / 'proofs').glob(
                'WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H1.lean')
        cmd = [sys.executable, str(HERE / 'certificate.py')]
        with tempfile.TemporaryDirectory() as work:
            generated = Path(work) / 'fragment.lean'
            subprocess.run([*cmd, '--proof', str(proof), '--write', str(generated)], check=True)
            data = generated.read_bytes()
            offset = data.index(b'0x') + 2
            altered = data[:offset] + b'f' + data[offset+1:]
            changed = Path(work) / 'altered.lean'
            changed.write_bytes(proof.read_bytes().replace(data, altered))
            result = subprocess.run([*cmd, '--proof', str(changed)], capture_output=True)
            self.assertNotEqual(result.returncode, 0)


if __name__ == '__main__':
    unittest.main()
