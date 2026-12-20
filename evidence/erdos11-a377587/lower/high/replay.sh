#!/bin/bash
# Run from a fresh scratch copy of this directory.
set -euo pipefail
export LC_ALL=C
case "${1:-quick}" in
    quick)
        tmp=quick
        mkdir "$tmp"
        patch -s high.cpp -o "$tmp/quarter0.cpp" < q0.patch
        for source in high.cpp "$tmp/quarter0.cpp"; do
            g++ -I. -std=c++20 -O3 -Wall -Wextra -Werror -fopenmp "$source" -o "$tmp/high"
            "$tmp/high" 109121517507288990 109121517507289020 7 14 1 > "$tmp/h14.csv"
            "$tmp/high" 1098188425434820000 1098188425434900000 7 15 1 > "$tmp/h15.csv"
            cmp controls/h14.csv <(sed 's/ *$//' "$tmp/h14.csv")
            cmp controls/h15.csv <(sed 's/ *$//' "$tmp/h15.csv")
        done
        g++ -std=c++20 -O3 -Wall -Wextra -Werror resieve.cpp -o "$tmp/second"
        head -n 4 checks/sample.csv | "$tmp/second"
        ;;
    0|1|2|3)
        index=$1
        dir="q$index"
        mkdir "$dir"
        cp h_run common.hpp audit_high.py "$dir/"
        if [[ "$index" == 0 ]]; then
            patch -s high.cpp -o "$dir/high.cpp" < q0.patch
        else
            cp high.cpp "$dir/high.cpp"
        fi
        # Last endpoint is 2^63, outside signed Bash arithmetic.
        bounds=(32768 2305843009213693952 4611686018427387904 6917529027641081856 9223372036854775808)
        (cd "$dir" && bash h_run "${bounds[index]}" "${bounds[index+1]}" 160000 "${2:-1}")
        mkdir -p tables
        mv "$dir/high.csv.gz" "tables/high-$index.csv.gz"
        ;;
    audit)
        bash run
        cmp checks/stripes.csv stripes.csv
        cmp checks/sample.csv sample.csv
        cmp checks/second.csv second.csv
        # Compressor versions may change the compressed hash.
        diff -u <(grep '\.csv$' checks/hashes.txt) <(grep '\.csv$' hashes.txt)
        ;;
    sample)
        g++ -std=c++20 -O3 -Wall -Wextra -Werror resieve.cpp -o resieve
        ./resieve < checks/sample.csv > second.csv
        cmp second.csv checks/second.csv
        ;;
    *) exit 2 ;;
esac
