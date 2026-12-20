import unittest

from audit import Method, check_coverage, read
from seeds import Case


class OrbitTests(unittest.TestCase):
    def test_real_tables_detect_missing_rotation_and_duplicate(self) -> None:
        ordered, forest = read(Method.ORDERED), read(Method.FOREST)
        check_coverage(ordered, forest)
        index = next(i for i, r in enumerate(ordered)
                     if r.seed.case is Case.MISSED and min(r.seed.orbit()) != r.seed)
        without = ordered[:index] + ordered[index+1:]
        with self.assertRaises(ValueError):
            check_coverage(without, forest)
        with self.assertRaises(ValueError):
            check_coverage(ordered, forest + [forest[-1]])
