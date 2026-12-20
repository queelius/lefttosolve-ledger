#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo 'aa7c8637968eaa749024b4cb85e59637fe4f0b7d2a00d4047eae4fea5bc8bcd1  isabelle/lrat_isa_export.ll' | sha256sum -c -
"${CLANG:-clang}" -O3 -c isabelle/lrat_isa_export.ll -o checker.o
"${CC:-cc}" -std=c11 -Wall -Wextra -Wpedantic -O3 driver.c isabelle/lib_isabelle_llvm.c checker.o -o lrat_isa
