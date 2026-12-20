/* Small C11 file driver for Peter Lammich's unchanged Isabelle/LLVM checker.
 * Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6).
 * This driver, compiler and OS are outside the verified part. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "isabelle/lrat_isa_export.h"

_Static_assert(sizeof(size_t) == 8, "The export requires a 64-bit target");
static FILE *proof;

size_t fread_from_proof(void *data, size_t size) {
    return fread(data, 1, size, proof);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *source = fopen(argv[1], "rb");
    if (!source || fseek(source, 0, SEEK_END)) return 2;
    const long length = ftell(source);
    if (length <= 0 || fseek(source, 0, SEEK_SET)) return 2;
    uint8_t *bytes = malloc((size_t)length);
    if (!bytes || fread(bytes, 1, (size_t)length, source) != (size_t)length) return 2;
    if (fclose(source)) return 2;
    proof = fopen(argv[2], "rb");
    if (!proof) return 2;
    const uint8_t accepted = lrat_checker(bytes, length);
    free(bytes);
    if (ferror(proof) || fclose(proof)) return 2;
    if (accepted != 1) return 1;
    puts("s VERIFIED UNSAT");
    return 0;
}
