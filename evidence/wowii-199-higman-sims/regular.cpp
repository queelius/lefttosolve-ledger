// Exact majority-set and two-sided partition counts for small regular joins.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
constexpr int limit = 8;
using Mask = unsigned;
using Count = std::uint64_t;
using Lines = std::array<Mask, limit>;
using Parts = std::vector<Mask>;
using Options = std::array<std::vector<Mask>,limit>;
constexpr Mask bit(int i) { return 1u << i; }

struct Stats {
    Count total = 0;
    Count twins = 0;
    Count rigid = 0;
    Count no_set = 0;
};

constexpr Count choose(int a, int b) {
    Count w = 1;
    for (int j = 1; j <= b; ++j) w = w * (a + 1 - j) / j;
    return w;
}

struct Group {
    int start, size, remaining;
};
using Groups = std::array<Group, limit>;

struct Search {
    int m, degree;
    Mask all;
    Lines rows{}, cols{};
    Stats counts;
    explicit Search(int n, int r) : m(n), degree(r), all(bit(m)-1) {}

    bool twins(const Lines& lines) const {
        for (int i=0; i<m; ++i)
            for (int j=0; j<i; ++j)
                if (lines[i]==lines[j]) return true;
        return false;
    }

    // Rows of 'lines' are the neighbor sets on the opposite side.
    bool collect(const Lines& lines, Options& options) const {
        bool found = false;
        for (Mask part=1; part<=all; ++part) {
            const int size=std::popcount(part);
            if (size>1 && size>=2*degree) continue;
            bool ok=true;
            for (int i=0; i<m; ++i) {
                int hits=std::popcount(part&lines[i]);
                if (hits && 2*hits<=size) {
                    ok=false;
                    break;
                }
            }
            if (ok) {
                options[std::countr_zero(part)].push_back(part);
                found |= size>1;
            }
        }
        return found;
    }

    bool cover_columns(Mask todo, const Parts& left, const Options& right) const {
        if (!todo) return true;
        for (Mask y:right[std::countr_zero(todo)]) {
            if ((todo&y)!=y) continue;
            bool ok=true;
            for (Mask x:left) {
                int nx=0, ny=0;
                for (Mask u=x; u; u&=u-1)
                    nx += (rows[std::countr_zero(u)] & y) != 0;
                for (Mask v=y; v; v&=v-1)
                    ny += (cols[std::countr_zero(v)] & x) != 0;
                // Majority is already checked. If the block is nonempty,
                // every row and every column of the block must meet it.
                if (nx && (nx!=std::popcount(x) || ny!=std::popcount(y))) {
                    ok=false;
                    break;
                }
            }
            if (ok && cover_columns(todo^y,left,right)) return true;
        }
        return false;
    }

    bool cover_rows(Mask todo, Parts& taken, const Options& left, const Options& right) const {
        if (!todo)
            return static_cast<int>(taken.size())<m && cover_columns(all,taken,right);
        for (Mask x:left[std::countr_zero(todo)]) {
            if ((x&todo)!=x) continue;
            taken.push_back(x);
            if (cover_rows(todo^x,taken,left,right)) return true;
            taken.pop_back();
        }
        return false;
    }

    void classify(Count weight) {
        counts.total+=weight;
        if (twins(rows)||twins(cols)) {
            counts.twins+=weight;
            return;
        }
        Options left, right;
        bool a=collect(cols,left), b=collect(rows,right);
        if (!a && !b) counts.no_set+=weight;
        // With all singletons on one side, two vertices grouped on the
        // other side have identical neighborhoods.
        Parts part;
        if (!a || !b || !cover_rows(all,part,left,right)) counts.rigid+=weight;
    }

    // Columns sharing the same prefix are interchangeable. Select a prefix
    // of each such group and multiply by the number of labeled choices.
    void split(int line, const Groups& current, int ng, int g, int need, Mask picked,
               Groups& next, int out, Count weight) {
        if (g==ng) {
            if (need) return;
            rows[line]=picked;
            for (Mask s=picked; s; s&=s-1) cols[std::countr_zero(s)]|=bit(line);
            if (line+1==m) classify(weight);
            else {
                Groups more;
                split(line+1,next,out,0,degree,0,more,0,weight);
            }
            for (Mask s=picked; s; s&=s-1) cols[std::countr_zero(s)]^=bit(line);
            return;
        }
        auto [start,size,demand]=current[g];
        const int lo=std::max(demand==m-line ? size:0, need-(m-start-size));
        const int hi=demand ? std::min(need,size):0;
        for (int k=lo; k<=hi; ++k) {
            int n=out;
            if (k) next[n++]={start,k,demand-1};
            if (k<size) next[n++]={start+k,size-k,demand};
            split(line,current,ng,g+1,need-k,picked|((bit(k)-1)<<start),next,n,
                  weight*choose(size,k));
        }
    }

    Stats run() {
        Groups start{},next{};
        start[0]={0,m,degree};
        split(0,start,1,0,degree,0,next,0,1);
        return counts;
    }
};
} // namespace

int main(int argc,char** argv) {
    int end=limit;
    if (argc==2 && std::string_view(argv[1])=="--quick") end=6;
    else if (argc!=1) throw std::invalid_argument("argument");
    std::cout<<"m,r,total,has_twins,only_singleton_partition,no_nonsingleton_majority_set\n";
    for (int m=3;m<=end;++m)
        for (int r=1;r<=m/2;++r) {
            Stats s=Search(m,r).run();
            std::cout<<m<<','<<r<<','<<s.total<<','<<s.twins<<','<<s.rigid<<','<<s.no_set<<'\n';
        }
}
