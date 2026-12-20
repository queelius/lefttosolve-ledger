#!/bin/bash
# Run in a clean copy. These numerical checks are supplementary to the proofs.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset PYTHONOPTIMIZE
python3 -B triangular.py
python3 -B window.py
python3 -B pairs.py
uv run --no-project --with sympy==1.14.0 python -B check.py
uv run --no-project --with python-flint==0.9.0 bash -ec '
    for test in allpowers scales validate_gap periodic; do
        python -B "$test.py"
    done
'
