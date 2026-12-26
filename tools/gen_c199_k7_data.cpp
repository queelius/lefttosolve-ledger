// Generate all 8 compact Lean 4.33.1 certificate data modules for Conjecture 199 k = 7:
//   out/data_dom1.lean    (inter=1: init tree + 6 survivors, 90 asks)
//   out/data_dom2s.lean   (inter=2: init tree + 10 non-extremal unique seeds, 422 asks)
//   out/data_dombigA.lean (inter=2 BIG1 child mask=1765, 830 asks)
//   out/data_dombigB.lean (inter=2 BIG1 other 23 children, 673 asks)
//   out/data_m_r0_13.lean (missed InitCert + rounds 0..13 -> 12 live seeds, 1012 asks)
//   out/data_m_r14_16.lean(missed rounds 14..16: 12 -> 4 live seeds, 624 asks)
//   out/data_m_r17.lean   (missed round 17: 4 -> 1 live seed, 1138 asks)
//   out/data_m_r18.lean   (missed round 18: 1 -> 0 live seeds, 932 asks)
// Also prints out/k7_manifest.json with exact seed lists, root masks, and sizes.
#include <bits/stdc++.h>
using namespace std;
using Set = uint32_t;
constexpr Set singleton(int i) { return Set{1} << i; }
constexpr int sz(Set s) { return __builtin_popcount(s); }
constexpr int vtx(Set s) { return __builtin_ctz(s); }
constexpr Set head(Set s) { return s & -s; }
using Vec = vector<Set>;

static const vector<int> VALID_MASKS = {0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20};
static const vector<int> SING_MASKS  = {0, 1, 2, 4, 8, 16};
static const vector<int> DOM1_MASKS  = {2, 4, 8, 10, 16, 18, 20};
static const vector<int> DOM2_MASKS  = {2, 8, 10, 16, 18};

int pull_mask(int a, bool flip, int m) {
    int out = 0;
    for (int i = 0; i < 5; ++i) {
        int src = flip ? (a + 5 - i) % 5 : (a + i) % 5;
        if ((m >> src) & 1) out |= (1 << i);
    }
    return out;
}
vector<int> canon7(const vector<int> &xs) {
    vector<int> best;
    for (int f = 0; f < 2; ++f)
        for (int a = 0; a < 5; ++a) {
            vector<int> img;
            img.reserve(xs.size());
            for (int m : xs) img.push_back(pull_mask(a, f != 0, m));
            sort(img.begin(), img.end());
            if (best.empty() || img < best) best = img;
        }
    return best;
}

struct Graph {
    Vec neighbor;
    int n() const { return (int)neighbor.size(); }
    Set all() const { return singleton(n()) - 1; }
    int deg(int i) const { return sz(neighbor[i]); }
    bool has_edge(int i, int j) const { return (neighbor[i] >> j) & 1; }
    Graph add(Set m) const {
        Graph g = *this;
        g.neighbor.push_back(m);
        for (int j = 0; j < n(); ++j)
            if (m & singleton(j)) g.neighbor[j] |= singleton(n());
        return g;
    }
    Set component(Set s) const {
        Set seen = head(s), fringe = seen;
        while (fringe) {
            Set fresh = neighbor[vtx(fringe)] & s & ~seen;
            seen |= fresh;
            fringe = (fringe ^ head(fringe)) | fresh;
        }
        return seen;
    }
    int edges(Set s) const {
        int e = 0;
        while (s) { int i = vtx(s); s ^= head(s); e += sz(s & neighbor[i]); }
        return e;
    }
    template <class P> bool some(int k, P p) const {
        if (k > n()) return false;
        for (Set s = singleton(k) - 1; s <= all();) {
            if (p(s)) return true;
            Set q = s + head(s);
            s = q | (((s ^ q) >> 2) / head(s));
        }
        return false;
    }
    vector<int> tree_order(Set s) const {
        int root = vtx(s);
        vector<int> q{root};
        Set seen = singleton(root);
        for (size_t idx = 0; idx < q.size(); ++idx) {
            int u = q[idx];
            Set nb = neighbor[u] & s & ~seen;
            while (nb) { int w = vtx(nb); nb ^= head(nb); seen |= singleton(w); q.push_back(w); }
        }
        reverse(q.begin(), q.end());
        for (size_t i = 0; i + 1 < q.size(); ++i) {
            int cnt = 0;
            for (size_t j = i + 1; j < q.size(); ++j) if (has_edge(q[i], q[j])) cnt++;
            if (cnt != 1) throw logic_error("tree_order failed!");
        }
        return q;
    }
    uint64_t find_tree10() const {
        uint64_t witness = 0;
        bool found = some(10, [&](Set s) {
            if (edges(s) == 9 && component(s) == s) {
                auto ord = tree_order(s);
                uint64_t code = 0;
                for (int p = 0; p < 10; ++p) code |= (uint64_t(ord[p]) << (5 * p));
                witness = code;
                return true;
            }
            return false;
        });
        return found ? witness : UINT64_MAX;
    }
    Set deficient(int k) const {
        Set out = 0;
        for (int i = 0; i < n(); ++i) if (deg(i) < k) out |= singleton(i);
        return out;
    }
};

uint64_t pack_forest9(const Graph &g, const Vec &comps) {
    vector<int> verts;
    uint64_t b = 0;
    for (size_t ci = 0; ci < comps.size(); ++ci) {
        auto ord = g.tree_order(comps[ci]);
        if (ci > 0) b |= (1ULL << (verts.size() - 1));
        for (int v : ord) verts.push_back(v);
    }
    if (verts.size() != 9) throw logic_error("forest size != 9");
    uint64_t w = 0;
    for (int p = 0; p < 9; ++p) w |= (uint64_t(verts[p]) << (5 * p));
    return (b << 45) | w;
}

struct Forest {
    Set mask;
    Vec comps;
    bool kills(Set m) const {
        for (Set c : comps) if (sz(m & c) != 1) return false;
        return true;
    }
};

struct Eligible {
    vector<bool> mask;
    vector<Forest> forests;
    void exclude(const Vec &comps, Set extra, int i, Set chosen) {
        if (i == (int)comps.size()) {
            Set sub = extra;
            for (;;) {
                mask[chosen | sub] = false;
                if (!sub) break;
                sub = (sub - 1) & extra;
            }
            return;
        }
        for (Set part = comps[i]; part; part ^= head(part))
            exclude(comps, extra, i + 1, chosen | head(part));
    }
    Eligible(const Graph &g, int k, bool dom, bool collect) : mask(singleton(g.n()), true) {
        Set saturated = 0;
        for (int i = 0; i < g.n(); ++i) if (g.deg(i) == k + 1) saturated |= singleton(i);
        for (Set s = 1; s <= g.all(); ++s)
            if (sz(s) > k + 1 || (s & saturated) || !mask[s ^ head(s)] || (g.neighbor[vtx(s)] & s))
                mask[s] = false;
        if (dom) for (Set s = 0; s <= g.all(); s += 32) mask[s] = false;
        Vec components;
        g.some(k + 2, [&](Set s) {
            int e = g.edges(s);
            if (e >= k + 2) return false;
            components.clear();
            for (Set rest = s; rest;) {
                Set b = g.component(rest);
                components.push_back(b);
                rest ^= b;
            }
            if (e + (int)components.size() == k + 2) {
                exclude(components, g.all() ^ s, 0, 0);
                if (collect) forests.push_back({s, components});
            }
            return false;
        });
    }
};

using Key = uint64_t;
constexpr Key repr(Set m) {
    int i = 0;
    for (Set r : {0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20}) {
        if (r == m) return Key(1) << (i * 4);
        ++i;
    }
    throw logic_error("mask");
}

struct System {
    int k;
    unordered_set<Key> possible;
    vector<vector<int>> live_seeds;
    void include(const Vec &marks) {
        vector<int> seed(marks.begin(), marks.end());
        sort(seed.begin(), seed.end());
        live_seeds.push_back(seed);
        for (int f : {1, 4})
            for (int a = 0; a < 5; ++a) {
                vector<Key> sums{0};
                for (auto m : marks) {
                    Set rot = 0;
                    for (int i = 0; i < 5; ++i)
                        if (m & singleton(i)) rot |= singleton((a + f * i) % 5);
                    Key v = repr(rot);
                    int n = sums.size();
                    for (int i = 0; i < n; ++i) sums.push_back(sums[i] + v);
                }
                possible.insert(sums.begin(), sums.end());
            }
    }
    uint64_t find_miss(const Graph &g) const {
        for (int a = 0; a < g.n(); ++a) {
            Set high = g.all() & ~(singleton(a + 1) - 1);
            for (Set t = g.neighbor[a] & high; t; t ^= head(t)) {
                int b = vtx(t);
                for (Set r = t ^ head(t); r; r ^= head(r)) {
                    int e = vtx(r);
                    for (Set x = g.neighbor[b] & high; x; x ^= head(x)) {
                        int c = vtx(x);
                        for (Set y = g.neighbor[e] & g.neighbor[c] & high; y; y ^= head(y)) {
                            array<int, 5> cyc = {a, b, c, vtx(y), e};
                            Set missing = g.all();
                            for (int v : cyc) missing &= ~g.neighbor[v];
                            if (!missing) continue;
                            if (possible.empty()) {
                                int u = vtx(missing);
                                return uint64_t(cyc[0]) | (uint64_t(cyc[1]) << 5) | (uint64_t(cyc[2]) << 10)
                                     | (uint64_t(cyc[3]) << 15) | (uint64_t(cyc[4]) << 20)
                                     | (uint64_t(u) << 25) | (31ULL << 30);
                            }
                            Key kval[31]{};
                            for (int j = 0; j < g.n(); ++j) {
                                Set m = 0;
                                for (int i = 0; i < 5; ++i)
                                    if (g.neighbor[cyc[i]] & singleton(j)) m |= singleton(i);
                                kval[j] = repr(m);
                            }
                            while (missing) {
                                int u = vtx(missing); missing ^= head(missing);
                                Key mask = 0; bool near = false;
                                vector<int> nbs;
                                for (int w = 0; w < g.n(); ++w)
                                    if (g.has_edge(u, w)) {
                                        nbs.push_back(w);
                                        mask += kval[w];
                                        if (kval[w] != 1) near = true;
                                    }
                                if (!near) continue;
                                if ((int)nbs.size() <= k) {
                                    if (!possible.contains(mask))
                                        return uint64_t(cyc[0]) | (uint64_t(cyc[1]) << 5) | (uint64_t(cyc[2]) << 10)
                                             | (uint64_t(cyc[3]) << 15) | (uint64_t(cyc[4]) << 20)
                                             | (uint64_t(u) << 25) | (31ULL << 30);
                                } else {
                                    for (int idx = 0; idx < (int)nbs.size(); ++idx) {
                                        Key sub = mask - kval[nbs[idx]];
                                        if (sub != Key(k) && !possible.contains(sub))
                                            return uint64_t(cyc[0]) | (uint64_t(cyc[1]) << 5) | (uint64_t(cyc[2]) << 10)
                                                 | (uint64_t(cyc[3]) << 15) | (uint64_t(cyc[4]) << 20)
                                                 | (uint64_t(u) << 25) | (uint64_t(idx) << 30);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return UINT64_MAX;
    }
};

struct CertNode {
    int kind; // 1 = miss, 2 = ask
    uint64_t val = 0;
    int u = 0;
    vector<uint64_t> forests;
    Vec surv_masks;
    vector<CertNode> children;
    int count_asks() const {
        if (kind != 2) return 0;
        int s = 1; for (auto &c : children) s += c.count_asks(); return s;
    }
};

Vec lean_valid_canon_masks(const Graph &g, bool dom, int u) {
    int n = g.n();
    Set forb = 0;
    for (int i = 0; i < n; ++i)
        if (g.deg(i) >= 8 || g.has_edge(i, u)) forb |= singleton(i);
    Vec earlier(n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (j != u && g.neighbor[i] == g.neighbor[j]) earlier[i] |= singleton(j);
    vector<pair<Set, int>> cur = {{0, 0}};
    for (int i = 0; i < n; ++i) {
        vector<pair<Set, int>> nxt;
        nxt.reserve(cur.size() * 2);
        Set ri = g.neighbor[i] & (singleton(i) - 1);
        bool allowed_i = !(forb & singleton(i));
        Set treq = earlier[i];
        if (i == u) {
            for (auto [m, cnt] : cur)
                if (cnt < 8 && (ri & m) == 0) nxt.push_back({m | singleton(i), cnt + 1});
        } else if (!allowed_i) {
            nxt = cur;
        } else {
            for (auto [m, cnt] : cur) {
                nxt.push_back({m, cnt});
                if (cnt < 8 && (ri & m) == 0 && (m & treq) == treq)
                    nxt.push_back({m | singleton(i), cnt + 1});
            }
        }
        cur.swap(nxt);
        if (dom && i == 4)
            cur.erase(remove_if(cur.begin(), cur.end(), [](auto p){ return p.first == 0; }), cur.end());
    }
    Vec out; out.reserve(cur.size());
    for (auto [m, cnt] : cur) out.push_back(m);
    return out;
}

struct Solver {
    const System &sys;
    int budget;
    bool emit;
    int asks = 0;
    bool refute(const Graph &g, CertNode &out) {
        uint64_t mk = sys.find_miss(g);
        if (mk != UINT64_MAX) { out.kind = 1; out.val = mk; return true; }
        if (++asks > budget || g.n() > 21) return false;
        Set need = g.deficient(sys.k);
        if (!need) return false;
        bool dom = sys.possible.empty();
        Eligible e(g, sys.k, dom, emit);
        Vec earlier(g.n());
        for (int i = 0; i < g.n(); ++i)
            for (int j = 0; j < i; ++j)
                if (g.neighbor[i] == g.neighbor[j]) earlier[i] |= singleton(j);
        vector<Vec> options(g.n());
        for (Set m = 1; m <= g.all(); ++m)
            if (e.mask[m]) {
                Set unordered = 0;
                for (Set x = m; x; x ^= head(x))
                    if (earlier[vtx(x)] & ~m) unordered |= head(x);
                for (Set r = m & need; r; r ^= head(r))
                    if (!(unordered & ~head(r))) options[vtx(r)].push_back(m);
            }
        unordered_map<Set, uint64_t> mcache;
        auto check_m = [&](Set m) -> uint64_t {
            auto it = mcache.find(m);
            if (it != mcache.end()) return it->second;
            uint64_t r = sys.find_miss(g.add(m));
            mcache[m] = r;
            return r;
        };
        int best_u = -1, best_live = 1e9, best_deg = -1, best_tot = 1e9;
        Vec best_lm;
        for (Set r = need; r; r ^= head(r)) {
            int v = vtx(r);
            Vec lm;
            for (Set m : options[v]) if (check_m(m) == UINT64_MAX) lm.push_back(m);
            int lc = lm.size(), d = g.deg(v), tc = options[v].size();
            if (lc < best_live || (lc == best_live && (d > best_deg || (d == best_deg && tc < best_tot)))) {
                best_u = v; best_live = lc; best_deg = d; best_tot = tc; best_lm = move(lm);
            }
        }
        if (!emit) {
            for (Set m : best_lm) { CertNode dummy; if (!refute(g.add(m), dummy)) return false; }
            return true;
        }
        Vec cands = lean_valid_canon_masks(g, dom, best_u);
        Vec dead;
        for (Set m : cands) if (!e.mask[m]) dead.push_back(m);
        vector<bool> cov(dead.size(), false);
        int rem = dead.size();
        vector<Forest> chosen_forests;
        while (rem > 0) {
            int best_f = -1, best_c = 0;
            for (int fi = 0; fi < (int)e.forests.size(); ++fi) {
                int c = 0;
                for (int di = 0; di < (int)dead.size(); ++di)
                    if (!cov[di] && e.forests[fi].kills(dead[di])) c++;
                if (c > best_c) { best_c = c; best_f = fi; }
            }
            chosen_forests.push_back(e.forests[best_f]);
            for (int di = 0; di < (int)dead.size(); ++di)
                if (!cov[di] && e.forests[best_f].kills(dead[di])) { cov[di] = true; rem--; }
        }
        Vec survivors;
        for (Set m : cands) {
            bool killed = false;
            for (const auto &f : chosen_forests) if (f.kills(m)) { killed = true; break; }
            if (!killed) survivors.push_back(m);
        }
        out.kind = 2; out.u = best_u; out.surv_masks = survivors;
        out.forests.clear();
        for (const auto &f : chosen_forests) out.forests.push_back(pack_forest9(g, f.comps));
        out.children.resize(survivors.size());
        for (size_t idx = 0; idx < survivors.size(); ++idx) {
            uint64_t mk2 = check_m(survivors[idx]);
            if (mk2 != UINT64_MAX) { out.children[idx].kind = 1; out.children[idx].val = mk2; }
            else if (!refute(g.add(survivors[idx]), out.children[idx])) throw logic_error("child fail");
        }
        return true;
    }
};

struct ForestTab {
    vector<uint64_t> vals;
    unordered_map<uint64_t, int> idx;
    int intern(uint64_t f) {
        auto it = idx.find(f);
        if (it != idx.end()) return it->second;
        int id = vals.size();
        vals.push_back(f);
        idx[f] = id;
        return id;
    }
    void collect(const CertNode &c) {
        if (c.kind != 2) return;
        for (uint64_t f : c.forests) intern(f);
        for (auto &ch : c.children) collect(ch);
    }
    static void write_tree(ostream &os, const vector<uint64_t> &v) {
        if (v.empty()) { os << "(.L 0)"; return; }
        if (v.size() == 1) { os << "(.L 0x" << hex << v[0] << dec << ")"; return; }
        vector<uint64_t> ev, od;
        for (size_t i = 0; i < v.size(); ++i) (i % 2 == 0 ? ev : od).push_back(v[i]);
        os << "(.N "; write_tree(os, ev); os << " "; write_tree(os, od); os << ")";
    }
    void emit(ostream &os, const string &name) const {
        os << "private def " << name << " : FTree := ";
        write_tree(os, vals);
        os << "\n\n";
    }
};

void write_cert(ostream &os, const CertNode &c, const ForestTab &ft) {
    if (c.kind == 1) os << ".M 0x" << hex << c.val << dec;
    else {
        os << ".A " << c.u << " [";
        for (size_t i = 0; i < c.forests.size(); ++i) { if (i) os << ","; os << ft.idx.at(c.forests[i]); }
        os << "] [";
        for (size_t i = 0; i < c.children.size(); ++i) { if (i) os << ","; write_cert(os, c.children[i], ft); }
        os << "]";
    }
}

void write_seed(ostream &os, const vector<int> &s) {
    os << "[";
    for (size_t i = 0; i < s.size(); ++i) { if (i) os << ","; os << s[i]; }
    os << "]";
}
void write_seed_list(ostream &os, const vector<vector<int>> &v) {
    os << "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) os << ","; write_seed(os, v[i]); }
    os << "]";
}

// Compact SplitEmitter: zero duplicated cert text! Every split row gets a short `rwN` alias,
// and a 1-letter `V` abbrev avoids repeating `verify fTab dom live` on every split theorem.
struct CompactEmitter {
    ostream &os;
    const ForestTab &ft;
    string ft_name;
    string v_name;
    int sub_id = 0;
    int row_id = 0;

    void emit_split(const string &def_name, const string &thm_name,
                    int d, const string &rows_expr, int n, const CertNode &c, int max_asks = 70) {
        if (c.count_asks() <= max_asks) {
            os << "private def " << def_name << " : Cert := ";
            write_cert(os, c, ft);
            if (c.count_asks() >= 8) os << "\nset_option maxHeartbeats 16000000 in";
            os << "\nprivate theorem " << thm_name
               << " : " << v_name << " " << d << " (" << rows_expr << ") " << n << " " << def_name
               << " = true := by decide +kernel\n";
            return;
        }
        string rname = rows_expr;
        if (rows_expr.size() > 10) {
            rname = "rw" + to_string(row_id++);
            os << "private def " << rname << " : Rows := " << rows_expr << "\n";
        }
        vector<string> cdefs, cthms;
        for (size_t i = 0; i < c.children.size(); ++i) {
            string child_rows = "extend " + rname + " " + to_string(n) + " " + to_string(c.surv_masks[i]);
            if (c.children[i].kind == 1) {
                ostringstream tmp; write_cert(tmp, c.children[i], ft);
                cdefs.push_back(tmp.str());
                cthms.push_back("(by decide +kernel : " + v_name + " "
                    + to_string(d - 1) + " (" + child_rows + ") " + to_string(n + 1)
                    + " (" + tmp.str() + ") = true)");
            } else {
                int cid = sub_id++;
                string cd = "sc" + to_string(cid), ct = "st" + to_string(cid);
                emit_split(cd, ct, d - 1, child_rows, n + 1, c.children[i], max_asks);
                cdefs.push_back(cd); cthms.push_back(ct);
            }
        }
        os << "private def " << def_name << " : Cert := .A " << c.u << " [";
        for (size_t i = 0; i < c.forests.size(); ++i) { if (i) os << ","; os << ft.idx.at(c.forests[i]); }
        os << "] [";
        for (size_t i = 0; i < cdefs.size(); ++i) { if (i) os << ","; os << cdefs[i]; }
        os << "]\nset_option maxHeartbeats 16000000 in\nprivate theorem " << thm_name
           << " : " << v_name << " " << d << " " << rname << " " << n << " " << def_name << " = true := by\n"
           << "  refine verify_ask_split (surv := [";
        for (size_t i = 0; i < c.surv_masks.size(); ++i) { if (i) os << ","; os << c.surv_masks[i]; }
        os << "]) (by decide +kernel) (by decide +kernel) ?_\n  simp only [covered, Bool.and_eq_true]\n";
        if (cthms.size() == 1) os << "  exact " << cthms[0] << "\n";
        else {
            os << "  refine ⟨";
            for (size_t i = 0; i < cthms.size(); ++i) { if (i) os << ","; os << cthms[i]; }
            os << "⟩\n";
        }
    }
};

struct InitNode { int kind; uint64_t val = 0; vector<InitNode> children; };
InitNode build_init_tree(const Graph &g, const vector<int> &alpha, int rem, int start,
                         vector<int> &chosen, const set<vector<int>> &live0, bool is_missed) {
    uint64_t tw = g.find_tree10();
    if (tw != UINT64_MAX) return {0, tw, {}};
    if (rem == 0) {
        auto key = is_missed ? canon7(chosen) : chosen;
        if (!live0.count(key)) throw logic_error("missing live0 survivor!");
        return {1, 0, {}};
    }
    InitNode node{2, 0, {}};
    for (int i = start; i < (int)alpha.size(); ++i) {
        chosen.push_back(alpha[i]);
        node.children.push_back(build_init_tree(g.add(alpha[i] + (is_missed ? 32 : 0)), alpha, rem - 1, i, chosen, live0, is_missed));
        chosen.pop_back();
    }
    return node;
}
void write_init(ostream &os, const InitNode &n) {
    if (n.kind == 0) os << ".T 0x" << hex << n.val << dec;
    else if (n.kind == 1) os << ".S";
    else {
        os << ".B [";
        for (size_t i = 0; i < n.children.size(); ++i) { if (i) os << ","; write_init(os, n.children[i]); }
        os << "]";
    }
}

struct Case { Graph graph; vector<int> seed; int round = 0; CertNode cert; };

int main() {
    system("mkdir -p out");
    // ====== PART 1: MISSED PENTAGONS ======
    vector<Case> missed;
    {
        vector<int> cur(7);
        auto dfs = [&](auto &&self, int pos, int start_idx) -> void {
            if (pos == 7) {
                if (cur[6] == 0) return;
                if (canon7(cur) != cur) return;
                Graph g{{18, 5, 10, 20, 9}};
                g = g.add(0);
                for (int m : cur) g = g.add(m + 32);
                if (g.find_tree10() == UINT64_MAX) missed.push_back({g, cur});
                return;
            }
            for (int i = start_idx; i < (int)VALID_MASKS.size(); ++i) { cur[pos] = VALID_MASKS[i]; self(self, pos + 1, i); }
        };
        dfs(dfs, 0, 0);
    }
    set<vector<int>> live0_set;
    for (auto &a : missed) live0_set.insert(a.seed);

    struct RoundData { vector<vector<int>> live_before; vector<int> settled; };
    vector<RoundData> rounds;
    for (int cap : {1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 1500}) {
        System sys{7, {}, {}};
        for (auto &a : missed) if (!a.round) { Vec m(a.seed.begin(), a.seed.end()); sys.include(m); }
        if (sys.live_seeds.empty()) break;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int idx = 0; idx < (int)missed.size(); ++idx) {
            auto &a = missed[idx];
            if (a.round) continue;
            Solver sr{sys, cap, false, 0};
            CertNode dummy;
            if (sr.refute(a.graph, dummy)) {
                Solver sr2{sys, cap, true, 0};
                if (!sr2.refute(a.graph, a.cert)) throw logic_error("emit fail");
                a.round = (int)rounds.size() + 1;
            }
        }
        vector<int> settled;
        for (int idx = 0; idx < (int)missed.size(); ++idx)
            if (missed[idx].round == (int)rounds.size() + 1) settled.push_back(idx);
        if (!settled.empty()) rounds.push_back({sys.live_seeds, settled});
    }
    cout << "Total missed rounds: " << rounds.size() << "\n";
    for (size_t r = 0; r < rounds.size(); ++r)
        cout << "  r=" << r << " live_before=" << rounds[r].live_before.size() << " settled=" << rounds[r].settled.size() << "\n";

    // Emit missed block helper: rounds [r_lo, r_hi] inclusive
    auto emit_missed_block = [&](const string &path, int r_lo, int r_hi, bool with_init) {
        ofstream os(path);
        ForestTab ft;
        for (int r = r_lo; r <= r_hi; ++r)
            for (int idx : rounds[r].settled) ft.collect(missed[idx].cert);
        ft.emit(os, "fTab");

        os << "private def liveSeeds : ℕ → List (List ℕ)\n";
        for (int r = r_lo; r <= r_hi; ++r) {
            os << "  | " << (r - r_lo) << " => "; write_seed_list(os, rounds[r].live_before); os << "\n";
        }
        os << "  | _ => ";
        if (r_hi + 1 < (int)rounds.size()) write_seed_list(os, rounds[r_hi + 1].live_before);
        else os << "[]";
        os << "\n\n";

        if (with_init) {
            Graph base{{18, 5, 10, 20, 9, 0}};
            vector<int> ch = {1};
            auto init_sing = build_init_tree(base.add(1 + 32), SING_MASKS, 6, 0, ch, live0_set, true);
            os << "private def initSingCert : InitCert := "; write_init(os, init_sing); os << "\n";
            os << "set_option maxHeartbeats 16000000 in\nprivate theorem initSing_ok : verifyInit (liveSeeds 0) 6 (extend baseRows 6 33) 7 [1] singMasks initSingCert = true := by decide +kernel\n\n";
            for (size_t i = 0; i < VALID_MASKS.size(); ++i) {
                vector<int> ch2 = {5, VALID_MASKS[i]};
                auto t = build_init_tree(base.add(5 + 32).add(VALID_MASKS[i] + 32), VALID_MASKS, 5, (int)i, ch2, live0_set, true);
                os << "private def initPairCert" << i << " : InitCert := "; write_init(os, t); os << "\n";
                os << "set_option maxHeartbeats 16000000 in\nprivate theorem initPair" << i
                   << "_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 " << (VALID_MASKS[i] + 32)
                   << ") 8 [" << VALID_MASKS[i] << ", 5] (validMasks.drop " << i << ") initPairCert" << i
                   << " = true := by decide +kernel\n\n";
            }
        }

        CompactEmitter ce{os, ft, "fTab", "V0"};
        for (int r = r_lo; r <= r_hi; ++r) {
            int lr = r - r_lo;
            int total_asks = 0;
            for (int idx : rounds[r].settled) total_asks += missed[idx].cert.count_asks();
            if (total_asks <= 70) {
                os << "private def roundCerts" << lr << " : List (List ℕ × Cert) := [\n";
                for (size_t k = 0; k < rounds[r].settled.size(); ++k) {
                    int idx = rounds[r].settled[k];
                    if (k) os << ",\n";
                    os << "  ("; write_seed(os, missed[idx].seed); os << ", ";
                    write_cert(os, missed[idx].cert, ft); os << ")";
                }
                os << "\n]\nset_option maxHeartbeats 16000000 in\nprivate theorem round" << lr
                   << "_ok : checkRound fTab liveSeeds " << lr << " roundCerts" << lr << " = true := by decide +kernel\n\n";
            } else {
                string vn = "Vr" + to_string(lr);
                os << "private abbrev " << vn << " := verify fTab false (liveSeeds " << lr << ")\n";
                ce.v_name = vn;
                vector<string> sdefs, sthms;
                for (size_t k = 0; k < rounds[r].settled.size(); ++k) {
                    int idx = rounds[r].settled[k];
                    ostringstream slit; write_seed(slit, missed[idx].seed);
                    string dn = "r" + to_string(lr) + "c" + to_string(k);
                    string tn = "r" + to_string(lr) + "t" + to_string(k);
                    ce.emit_split(dn, tn, 12, "seedRowsMissed " + slit.str(), 13, missed[idx].cert, 75);
                    sdefs.push_back(dn); sthms.push_back(tn);
                }
                os << "private def roundCerts" << lr << " : List (List ℕ × Cert) := [\n";
                for (size_t k = 0; k < rounds[r].settled.size(); ++k) {
                    int idx = rounds[r].settled[k];
                    if (k) os << ",\n";
                    os << "  ("; write_seed(os, missed[idx].seed); os << ", " << sdefs[k] << ")";
                }
                os << "\n]\nprivate theorem round" << lr << "_ok : checkRound fTab liveSeeds " << lr
                   << " roundCerts" << lr << " = true := by\n"
                   << "  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩\n"
                   << "  simp only [roundCerts" << lr << ", List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]\n";
                if (sthms.size() == 1) os << "  exact " << sthms[0] << "\n\n";
                else {
                    os << "  refine ⟨";
                    for (size_t k = 0; k < sthms.size(); ++k) { if (k) os << ", "; os << sthms[k]; }
                    os << "⟩\n\n";
                }
            }
        }
    };

    emit_missed_block("out/data_m_r0_13.lean", 0, 13, true);
    emit_missed_block("out/data_m_r14_16.lean", 14, 16, false);
    emit_missed_block("out/data_m_r17.lean", 17, 17, false);
    emit_missed_block("out/data_m_r18.lean", 18, 18, false);

    // ====== PART 2: DOMINATING PENTAGONS ======
    System dsys{7, {}, {}};
    // Dom inter=1 (6 survivors)
    {
        vector<Case> dc; set<vector<int>> dsurv;
        vector<int> cur(8);
        auto dfs = [&](auto &&self, int pos, int st) -> void {
            if (pos == 8) {
                Graph g{{18, 5, 10, 20, 9}};
                for (int m : cur) g = g.add(m);
                if (g.find_tree10() == UINT64_MAX) { dc.push_back({g, cur}); dsurv.insert(cur); }
                return;
            }
            for (int i = st; i < (int)DOM1_MASKS.size(); ++i) { cur[pos] = DOM1_MASKS[i]; self(self, pos + 1, i); }
        };
        dfs(dfs, 0, 0);
        for (auto &a : dc) {
            for (int cap : {1, 3, 8, 30, 200}) {
                Solver sr{dsys, cap, false, 0}; CertNode dummy;
                if (sr.refute(a.graph, dummy)) { Solver sr2{dsys, cap, true, 0}; sr2.refute(a.graph, a.cert); break; }
            }
        }
        Graph db{{18, 5, 10, 20, 9}}; vector<int> ch;
        auto itree = build_init_tree(db, DOM1_MASKS, 8, 0, ch, dsurv, false);
        ForestTab ft; for (auto &a : dc) ft.collect(a.cert);
        ofstream os("out/data_dom1.lean");
        ft.emit(os, "fTab");
        os << "private def dom1SurvSeeds : List (List ℕ) := ";
        { vector<vector<int>> ds; for (auto &a : dc) ds.push_back(a.seed); write_seed_list(os, ds); }
        os << "\nprivate def initDom1Cert : InitCert := "; write_init(os, itree); os << "\n";
        os << "set_option maxHeartbeats 16000000 in\nprivate theorem initDom1_ok : verifyInitDom dom1SurvSeeds 8 baseRows 5 [] dom1Masks initDom1Cert = true := by decide +kernel\n\n";
        os << "private abbrev VD := verify fTab true []\n";
        CompactEmitter ce{os, ft, "fTab", "VD"};
        for (size_t i = 0; i < dc.size(); ++i) {
            ce.emit_split("dom1Cert" + to_string(i), "dom1_" + to_string(i) + "_ok",
                          12, "seedRowsDom8 (dom1SurvSeeds.getD " + to_string(i) + " [])", 13, dc[i].cert, 75);
        }
    }

    // Dom inter=2 (21 survivors: 10 non-extremal unique + BIG1 [2,2,8,8,10,10,10])
    {
        vector<Case> dc; set<vector<int>> dsurv;
        vector<int> cur(7);
        auto dfs = [&](auto &&self, int pos, int st) -> void {
            if (pos == 7) {
                Graph g{{18, 5, 10, 20, 9}};
                for (int m : cur) g = g.add(m);
                if (g.find_tree10() == UINT64_MAX) { dc.push_back({g, cur}); dsurv.insert(cur); }
                return;
            }
            for (int i = st; i < (int)DOM2_MASKS.size(); ++i) { cur[pos] = DOM2_MASKS[i]; self(self, pos + 1, i); }
        };
        dfs(dfs, 0, 0);
        vector<Case> small_u;
        Case big_case;
        const vector<int> BIG_SEED = {2,2,8,8,10,10,10};
        const vector<int> BIG_MIRR = {2,2,16,16,18,18,18};
        for (auto &a : dc) {
            vector<int> refl;
            for (int m : a.seed) refl.push_back(pull_mask(2, true, m));
            sort(refl.begin(), refl.end());
            if (refl < a.seed) continue;
            for (int cap : {1, 3, 8, 30, 100, 400, 2000}) {
                Solver sr{dsys, cap, false, 0}; CertNode dummy;
                if (sr.refute(a.graph, dummy)) { Solver sr2{dsys, cap, true, 0}; sr2.refute(a.graph, a.cert); break; }
            }
            if (a.seed == BIG_SEED) big_case = a;
            else small_u.push_back(a);
        }
        // Emit dom2s (init tree for all 21 survivors + certs for 10 non-extremal unique seeds!)
        Graph db{{18, 5, 10, 20, 9}}; vector<int> ch;
        auto itree = build_init_tree(db, DOM2_MASKS, 7, 0, ch, dsurv, false);
        {
            ForestTab ft; for (auto &a : small_u) ft.collect(a.cert);
            ofstream os("out/data_dom2s.lean");
            ft.emit(os, "fTab");
            os << "private def dom2AllSurv : List (List ℕ) := ";
            { vector<vector<int>> ds; for (auto &a : dc) ds.push_back(a.seed); write_seed_list(os, ds); }
            os << "\nprivate def dom2SmallUniq : List (List ℕ) := ";
            { vector<vector<int>> ds; for (auto &a : small_u) ds.push_back(a.seed); write_seed_list(os, ds); }
            os << "\nprivate def initDom2Cert : InitCert := "; write_init(os, itree); os << "\n";
            os << "set_option maxHeartbeats 16000000 in\nprivate theorem initDom2_ok : verifyInitDom dom2AllSurv 7 baseRows 5 [] dom2Masks initDom2Cert = true := by decide +kernel\n\n";
            os << "private abbrev VD := verify fTab true []\n";
            CompactEmitter ce{os, ft, "fTab", "VD"};
            for (size_t i = 0; i < small_u.size(); ++i) {
                ce.emit_split("dom2sCert" + to_string(i), "dom2s_" + to_string(i) + "_ok",
                              12, "seedRowsDom7 (dom2SmallUniq.getD " + to_string(i) + " [])", 12, small_u[i].cert, 75);
            }
        }
        // Emit dombigA (ONLY child mask=1765, 830 asks) and dombigB (root forests + all other 23 children, 673 asks)!
        int idx_1765 = -1;
        for (size_t i = 0; i < big_case.cert.surv_masks.size(); ++i)
            if (big_case.cert.surv_masks[i] == 1765) idx_1765 = (int)i;
        if (idx_1765 < 0) throw logic_error("mask 1765 not found!");
        {
            ForestTab ftA; ftA.collect(big_case.cert.children[idx_1765]);
            ofstream os("out/data_dombigA.lean");
            ftA.emit(os, "fTab");
            os << "private abbrev VD := verify fTab true []\n";
            CompactEmitter ce{os, ftA, "fTab", "VD"};
            ce.emit_split("domBigACert", "domBigA_ok", 11,
                          "extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1765", 13,
                          big_case.cert.children[idx_1765], 75);
        }
        {
            // For dombigB: root forests + all children EXCEPT mask 1765!
            ForestTab ftB;
            for (uint64_t f : big_case.cert.forests) ftB.intern(f);
            for (size_t i = 0; i < big_case.cert.children.size(); ++i)
                if ((int)i != idx_1765) ftB.collect(big_case.cert.children[i]);
            ofstream os("out/data_dombigB.lean");
            ftB.emit(os, "fTab");
            os << "private abbrev VD := verify fTab true []\n";
            os << "private def bigRootU : ℕ := " << big_case.cert.u << "\n";
            os << "private def bigRootForests : List ℕ := [";
            for (size_t i = 0; i < big_case.cert.forests.size(); ++i) {
                if (i) os << ","; os << ftB.idx.at(big_case.cert.forests[i]);
            }
            os << "]\nprivate def bigOtherMasks : List ℕ := [";
            bool first = true;
            for (size_t i = 0; i < big_case.cert.surv_masks.size(); ++i) {
                if ((int)i == idx_1765) continue;
                if (!first) os << ","; first = false;
                os << big_case.cert.surv_masks[i];
            }
            os << "]\n";
            CompactEmitter ce{os, ftB, "fTab", "VD"};
            vector<string> thms;
            for (size_t i = 0; i < big_case.cert.children.size(); ++i) {
                if ((int)i == idx_1765) continue;
                uint32_t m = big_case.cert.surv_masks[i];
                string r_expr = "extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 " + to_string(m);
                string dn = "bigBc" + to_string(i), tn = "bigBt" + to_string(i);
                ce.emit_split(dn, tn, 11, r_expr, 13, big_case.cert.children[i], 75);
                thms.push_back(tn);
            }
            os << "set_option maxHeartbeats 16000000 in\nprivate theorem bigRoot_head_ok : "
               << "(Nat.ble (bigRootU + 1) 12 && Nat.ble ((neighbours (seedRowsDom7 [2,2,8,8,10,10,10]) 12 bigRootU).length + 1) 7 && "
               << "(bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).all (validForest (seedRowsDom7 [2,2,8,8,10,10,10]) 12)) = true := by decide +kernel\n";
            os << "set_option maxHeartbeats 16000000 in\nprivate theorem bigRoot_surv_ok : "
               << "((validCanonMasks true (seedRowsDom7 [2,2,8,8,10,10,10]) 12 bigRootU).filter fun m => "
               << "!((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) = [";
            for (size_t i = 0; i < big_case.cert.surv_masks.size(); ++i) {
                if (i) os << ","; os << big_case.cert.surv_masks[i];
            }
            os << "] := by decide +kernel\n";
        }
    }

    // Emit manifest JSON with exact live14, live17, live18 seed lists!
    {
        ofstream mf("out/k7_manifest.json");
        mf << "{\n";
        mf << "  \"live14\": "; write_seed_list(mf, rounds[14].live_before); mf << ",\n";
        mf << "  \"live17\": "; write_seed_list(mf, rounds[17].live_before); mf << ",\n";
        mf << "  \"live18\": "; write_seed_list(mf, rounds[18].live_before); mf << "\n";
        mf << "}\n";
    }
    cout << "ALL 8 DATA FILES GENERATED!\n";
}
