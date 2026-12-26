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
static const vector<int> DOM_MASKS   = {2, 8, 10, 16, 18};

int pull_mask(int a, bool flip, int m) {
    int out = 0;
    for (int i = 0; i < 5; ++i) {
        int src = flip ? (a + 5 - i) % 5 : (a + i) % 5;
        if ((m >> src) & 1) out |= (1 << i);
    }
    return out;
}

vector<int> canon6(const vector<int> &xs) {
    vector<int> best;
    for (int f = 0; f < 2; ++f) {
        for (int a = 0; a < 5; ++a) {
            vector<int> img;
            img.reserve(xs.size());
            for (int m : xs) img.push_back(pull_mask(a, f != 0, m));
            sort(img.begin(), img.end());
            if (best.empty() || img < best) best = img;
        }
    }
    return best;
}

bool sub_multiset(const vector<int> &a, const vector<int> &b) {
    for (int m : VALID_MASKS) {
        int ca = 0, cb = 0;
        for (int x : a) if (x == m) ca++;
        for (int x : b) if (x == m) cb++;
        if (ca > cb) return false;
    }
    return true;
}

bool sub_dihedral(const vector<int> &M, const vector<int> &seed) {
    for (int f = 0; f < 2; ++f) {
        for (int a = 0; a < 5; ++a) {
            vector<int> img;
            img.reserve(seed.size());
            for (int m : seed) img.push_back(pull_mask(a, f != 0, m));
            if (sub_multiset(M, img)) return true;
        }
    }
    return false;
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
        while (s) {
            int i = vtx(s); s ^= head(s);
            e += sz(s & neighbor[i]);
        }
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
            while (nb) {
                int w = vtx(nb); nb ^= head(nb);
                seen |= singleton(w);
                q.push_back(w);
            }
        }
        reverse(q.begin(), q.end());
        for (size_t i = 0; i + 1 < q.size(); ++i) {
            int cnt = 0;
            for (size_t j = i + 1; j < q.size(); ++j)
                if (has_edge(q[i], q[j])) cnt++;
            if (cnt != 1) throw logic_error("tree_order failed isTreeOrder!");
        }
        return q;
    }
    uint64_t find_tree9() const {
        uint64_t witness = 0;
        bool found = some(9, [&](Set s) {
            if (edges(s) == 8 && component(s) == s) {
                auto ord = tree_order(s);
                uint64_t code = 0;
                for (int p = 0; p < 9; ++p) code |= (uint64_t(ord[p]) << (4 * p));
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

uint64_t pack_forest(const Graph &g, const Vec &comps) {
    vector<int> verts;
    uint64_t b = 0;
    for (size_t ci = 0; ci < comps.size(); ++ci) {
        auto ord = g.tree_order(comps[ci]);
        if (ci > 0) b |= (1ULL << (verts.size() - 1));
        for (int v : ord) verts.push_back(v);
    }
    if (verts.size() != 8) throw logic_error("forest size != 8");
    uint64_t w = 0;
    for (int p = 0; p < 8; ++p) w |= (uint64_t(verts[p]) << (4 * p));
    return (b << 32) | w;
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
    uint32_t find_miss(const Graph &g) const {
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
                                return uint32_t(cyc[0]) | (uint32_t(cyc[1]) << 4) | (uint32_t(cyc[2]) << 8)
                                     | (uint32_t(cyc[3]) << 12) | (uint32_t(cyc[4]) << 16)
                                     | (uint32_t(u) << 20) | (15U << 24);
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
                                for (int w = 0; w < g.n(); ++w) {
                                    if (g.has_edge(u, w)) {
                                        nbs.push_back(w);
                                        mask += kval[w];
                                        if (kval[w] != 1) near = true;
                                    }
                                }
                                if (!near) continue;
                                if ((int)nbs.size() <= k) {
                                    if (!possible.contains(mask)) {
                                        return uint32_t(cyc[0]) | (uint32_t(cyc[1]) << 4) | (uint32_t(cyc[2]) << 8)
                                             | (uint32_t(cyc[3]) << 12) | (uint32_t(cyc[4]) << 16)
                                             | (uint32_t(u) << 20) | (15U << 24);
                                    }
                                } else {
                                    for (int idx = 0; idx < (int)nbs.size(); ++idx) {
                                        Key sub = mask - kval[nbs[idx]];
                                        if (sub != Key(k) && !possible.contains(sub)) {
                                            return uint32_t(cyc[0]) | (uint32_t(cyc[1]) << 4) | (uint32_t(cyc[2]) << 8)
                                                 | (uint32_t(cyc[3]) << 12) | (uint32_t(cyc[4]) << 16)
                                                 | (uint32_t(u) << 20) | (uint32_t(idx) << 24);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return UINT32_MAX;
    }
};

struct CertNode {
    int kind; // 0 = tree, 1 = miss, 2 = ask
    uint64_t val = 0;
    int u = 0;
    vector<uint64_t> forests;
    Vec surv_masks;
    vector<CertNode> children;
    int count_asks() const {
        if (kind != 2) return 0;
        int s = 1;
        for (const auto &c : children) s += c.count_asks();
        return s;
    }
};

Vec lean_valid_canon_masks(const Graph &g, bool dom, int u) {
    int n = g.n();
    Set forb = 0;
    for (int i = 0; i < n; ++i)
        if (g.deg(i) >= 7 || g.has_edge(i, u)) forb |= singleton(i);
    vector<pair<Set, int>> cur = {{0, 0}};
    for (int i = 0; i < n; ++i) {
        vector<pair<Set, int>> nxt;
        nxt.reserve(cur.size() * 2);
        Set ri = g.neighbor[i] & (singleton(i) - 1);
        bool allowed_i = !(forb & singleton(i));
        for (auto [m, cnt] : cur) {
            nxt.push_back({m, cnt});
            if (allowed_i && cnt < 7 && (ri & m) == 0)
                nxt.push_back({m | singleton(i), cnt + 1});
        }
        cur.swap(nxt);
    }
    Vec earlier(n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (g.neighbor[i] == g.neighbor[j]) earlier[i] |= singleton(j);
    Vec out;
    for (auto [m, cnt] : cur) {
        if (!(m & singleton(u))) continue;
        if (dom && (m % 32 == 0)) continue;
        bool canon = true;
        for (int i = 0; i < n; ++i)
            if (i != u && ((m >> i) & 1) && ((earlier[i] & ~singleton(u)) & ~m)) { canon = false; break; }
        if (canon) out.push_back(m);
    }
    return out;
}

struct Search {
    const System &sys;
    int budget;
    int visited = 0;
    bool emit;
    bool refute(const Graph &g, CertNode &out) {
        uint32_t mk = sys.find_miss(g);
        if (mk != UINT32_MAX) { out.kind = 1; out.val = mk; return true; }
        if (++visited > budget || g.n() > 21) return false;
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
        int u = vtx(need);
        for (Set r = need; r; r ^= head(r)) {
            int v = vtx(r);
            if (options[v].size() < options[u].size() ||
                (options[v].size() == options[u].size() && g.deg(v) < g.deg(u))) u = v;
        }
        if (!emit) {
            for (Set m : options[u]) { CertNode dummy; if (!refute(g.add(m), dummy)) return false; }
            return true;
        }
        Vec cands = lean_valid_canon_masks(g, dom, u);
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
        out.kind = 2; out.u = u; out.surv_masks = survivors;
        out.forests.clear();
        for (const auto &f : chosen_forests) out.forests.push_back(pack_forest(g, f.comps));
        out.children.resize(survivors.size());
        for (size_t idx = 0; idx < survivors.size(); ++idx)
            if (!refute(g.add(survivors[idx]), out.children[idx])) throw logic_error("child fail");
        return true;
    }
};

// Prefix-tree InitCert for ALL missed seeds (ZERO canon6 on 8007 tuples!)
struct InitNode {
    int kind; // 0 = tree, 1 = surv, 2 = branch
    uint64_t val = 0;
    vector<InitNode> children;
};

InitNode build_init_tree(const Graph &g, const vector<int> &alpha, int rem, int start,
                         vector<int> &chosen, const set<vector<int>> &live0) {
    uint64_t tw = g.find_tree9();
    if (tw != UINT64_MAX) return {0, tw, {}};
    if (rem == 0) {
        if (!live0.count(canon6(chosen))) throw logic_error("missing live0 survivor!");
        return {1, 0, {}};
    }
    InitNode node{2, 0, {}};
    for (int i = start; i < (int)alpha.size(); ++i) {
        chosen.push_back(alpha[i]);
        node.children.push_back(build_init_tree(g.add(alpha[i] + 32), alpha, rem - 1, i, chosen, live0));
        chosen.pop_back();
    }
    return node;
}

void write_init_lean(ostream &os, const InitNode &n) {
    if (n.kind == 0) os << ".tree 0x" << hex << n.val << dec;
    else if (n.kind == 1) os << ".surv";
    else {
        os << ".branch [";
        for (size_t i = 0; i < n.children.size(); ++i) {
            if (i) os << ",";
            write_init_lean(os, n.children[i]);
        }
        os << "]";
    }
}

void write_cert_inline(ostream &os, const CertNode &c) {
    if (c.kind == 0) os << ".tree 0x" << hex << c.val << dec;
    else if (c.kind == 1) os << ".miss 0x" << hex << c.val << dec;
    else {
        os << ".ask " << c.u << " [";
        for (size_t i = 0; i < c.forests.size(); ++i) {
            if (i) os << ",";
            os << "0x" << hex << c.forests[i] << dec;
        }
        os << "] [";
        for (size_t i = 0; i < c.children.size(); ++i) {
            if (i) os << ",";
            write_cert_inline(os, c.children[i]);
        }
        os << "]";
    }
}

// Recursively emit piecewise proof for any large CertNode (> max_asks asks)
// Each leaf theorem checks <= max_asks asks via `decide +kernel`, keeping peak RAM < 2 GB!
struct SplitEmitter {
    ostream &os;
    int sub_id = 0;
    int def_count = 0;

    // Emit a CertNode with sub-defs if > 15 asks so no single Lean def exceeds ~4 KB!
    string emit_cert_def(const CertNode &c, const string &name) {
        if (c.count_asks() <= 18) {
            def_count++;
            os << "private def " << name << " : Cert :=\n  ";
            write_cert_inline(os, c);
            os << "\n\n";
            return name;
        }
        vector<string> cnames;
        for (size_t i = 0; i < c.children.size(); ++i) {
            if (c.children[i].count_asks() <= 6) {
                ostringstream tmp;
                write_cert_inline(tmp, c.children[i]);
                cnames.push_back(tmp.str());
            } else {
                string cn = "subC" + to_string(sub_id++);
                emit_cert_def(c.children[i], cn);
                cnames.push_back(cn);
            }
        }
        def_count++;
        os << "private def " << name << " : Cert :=\n  .ask " << c.u << " [";
        for (size_t i = 0; i < c.forests.size(); ++i) {
            if (i) os << ",";
            os << "0x" << hex << c.forests[i] << dec;
        }
        os << "] [";
        for (size_t i = 0; i < cnames.size(); ++i) {
            if (i) os << ", ";
            os << cnames[i];
        }
        os << "]\n\n";
        return name;
    }

    // Emit a piecewise proof term of `verify dom live d rows n cert_expr = true`
    void emit_verify_proof(const string &thm_name, bool dom, const string &live_expr,
                           int d, const string &rows_expr, int n,
                           const CertNode &c, const string &cert_expr, int max_asks = 25) {
        if (c.count_asks() <= max_asks) {
            os << "set_option maxHeartbeats 8000000 in\n";
            os << "private theorem " << thm_name << " :\n  verify "
               << (dom ? "true" : "false") << " " << live_expr << " " << d << " (" << rows_expr
               << ") " << n << " " << cert_expr << " = true := by decide +kernel\n\n";
            return;
        }
        // Split at this .ask node!
        // First emit each child proof as a separate theorem (or inline decide +kernel if tiny)
        vector<string> child_thms;
        // Extract child exprs matching emit_cert_def? Simpler: pass explicit cert_expr for each child!
        // We already have c.children; emit each child as its own named Cert if not small, or use `c_j` directly!
        // Actually, emit child defs ONLY here so cert_expr is literally `.ask u fs [child_0, ...]`!
        throw logic_error("use emit_split_root");
    }

    // Combined: emit both def and piecewise theorem for a root Cert!
    void emit_split_tree(const string &def_name, const string &thm_name,
                         bool dom, const string &live_expr,
                         int d, const string &rows_expr, int n,
                         const CertNode &c, int max_asks = 22) {
        if (c.count_asks() <= max_asks) {
            def_count++;
            os << "private def " << def_name << " : Cert :=\n  ";
            write_cert_inline(os, c);
            os << "\n\n";
            os << "set_option maxHeartbeats 8000000 in\n";
            os << "private theorem " << thm_name << " :\n  verify "
               << (dom ? "true" : "false") << " " << live_expr << " " << d << " (" << rows_expr
               << ") " << n << " " << def_name << " = true := by decide +kernel\n\n";
            return;
        }
        // Recursive split at this .ask node! Inline tiny/miss children to keep def_count < 60!
        vector<string> cdefs, cthms;
        for (size_t i = 0; i < c.children.size(); ++i) {
            string child_rows = "extend (" + rows_expr + ") " + to_string(n) + " " + to_string(c.surv_masks[i]);
            if (c.children[i].count_asks() <= 5) {
                ostringstream tmp;
                write_cert_inline(tmp, c.children[i]);
                cdefs.push_back(tmp.str());
                cthms.push_back("(by decide +kernel : verify " + string(dom ? "true" : "false") + " " + live_expr
                    + " " + to_string(d - 1) + " (" + child_rows + ") " + to_string(n + 1) + " (" + tmp.str() + ") = true)");
            } else {
                int cid = sub_id++;
                string cd = "sc" + to_string(cid);
                string ct = "st" + to_string(cid);
                emit_split_tree(cd, ct, dom, live_expr, d - 1, child_rows, n + 1, c.children[i], max_asks);
                cdefs.push_back(cd);
                cthms.push_back(ct);
            }
        }
        def_count++;
        os << "private def " << def_name << " : Cert :=\n  .ask " << c.u << " [";
        for (size_t i = 0; i < c.forests.size(); ++i) {
            if (i) os << ",";
            os << "0x" << hex << c.forests[i] << dec;
        }
        os << "] [";
        for (size_t i = 0; i < cdefs.size(); ++i) {
            if (i) os << ", ";
            os << cdefs[i];
        }
        os << "]\n\n";
        // Now prove thm_name by `verify_ask_split` + one tiny `decide +kernel` for surv_masks equality!
        os << "private theorem " << thm_name << " :\n  verify "
           << (dom ? "true" : "false") << " " << live_expr << " " << d << " (" << rows_expr
           << ") " << n << " " << def_name << " = true := by\n";
        os << "  refine verify_ask_split (surv := [";
        for (size_t i = 0; i < c.surv_masks.size(); ++i) {
            if (i) os << ",";
            os << c.surv_masks[i];
        }
        os << "]) (by decide +kernel) (by decide +kernel) ?_\n";
        os << "  simp only [covered, Bool.and_eq_true, and_true]\n";
        if (cthms.size() == 1) {
            os << "  exact " << cthms[0] << "\n\n";
        } else {
            os << "  refine ⟨";
            for (size_t i = 0; i < cthms.size(); ++i) {
                if (i) os << ", ";
                os << cthms[i];
            }
            os << "⟩\n\n";
        }
    }
};

struct Case { Graph graph; vector<int> seed; Vec rows; int round = 0; CertNode cert; };

int main(int argc, char **argv) {
    string out_path = argc > 1 ? argv[1] : "/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/c199-k6/k6_data.lean";
    vector<Case> missed_cases;
    {
        vector<int> cur(6);
        auto dfs = [&](auto &&self, int pos, int start_idx) -> void {
            if (pos == 6) {
                if (cur[5] == 0) return;
                if (canon6(cur) != cur) return;
                Graph g{{18, 5, 10, 20, 9}};
                Vec rows = {0};
                for (int m : cur) rows.push_back(m + 32);
                for (Set r : rows) g = g.add(r);
                if (g.find_tree9() == UINT64_MAX) missed_cases.push_back({g, cur, rows});
                return;
            }
            for (int i = start_idx; i < (int)VALID_MASKS.size(); ++i) {
                cur[pos] = VALID_MASKS[i];
                self(self, pos + 1, i);
            }
        };
        dfs(dfs, 0, 0);
    }
    set<vector<int>> live0_set;
    for (auto &a : missed_cases) live0_set.insert(a.seed);

    struct RoundData { vector<vector<int>> live_before; vector<int> settled; };
    vector<RoundData> rounds;
    for (int cap : {1, 1, 1, 3, 3, 3, 8, 8, 30, 30, 100, 100, 400, 400}) {
        System sys{6, {}, {}};
        for (auto &a : missed_cases) if (!a.round) { Vec m(a.seed.begin(), a.seed.end()); sys.include(m); }
        if (sys.live_seeds.empty()) break;
        vector<int> settled;
        for (int idx = 0; idx < (int)missed_cases.size(); ++idx) {
            auto &a = missed_cases[idx];
            if (a.round) continue;
            Search sr{sys, cap, 0, false};
            CertNode dummy;
            if (sr.refute(a.graph, dummy)) {
                Search sr2{sys, cap, 0, true};
                if (!sr2.refute(a.graph, a.cert)) throw logic_error("emit fail");
                a.round = (int)rounds.size() + 1;
                settled.push_back(idx);
            }
        }
        if (!settled.empty()) rounds.push_back({sys.live_seeds, settled});
    }

    // Dominating seeds
    vector<uint64_t> dead_dom_trees;
    vector<Case> dom_cases;
    {
        vector<int> cur(6);
        auto dfs = [&](auto &&self, int pos, int start_idx) -> void {
            if (pos == 6) {
                Graph g{{18, 5, 10, 20, 9}};
                Vec rows;
                for (int m : cur) rows.push_back(m);
                for (Set r : rows) g = g.add(r);
                uint64_t tw = g.find_tree9();
                if (tw != UINT64_MAX) dead_dom_trees.push_back(tw);
                else dom_cases.push_back({g, cur, rows});
                return;
            }
            for (int i = start_idx; i < (int)DOM_MASKS.size(); ++i) {
                cur[pos] = DOM_MASKS[i];
                self(self, pos + 1, i);
            }
        };
        dfs(dfs, 0, 0);
    }
    {
        System sys{6, {}, {}};
        for (auto &a : dom_cases) {
            bool ok = false;
            for (int cap : {1, 3, 8, 30, 100, 400}) {
                Search sr{sys, cap, 0, false};
                CertNode dummy;
                if (sr.refute(a.graph, dummy)) {
                    Search sr2{sys, cap, 0, true};
                    if (!sr2.refute(a.graph, a.cert)) throw logic_error("dom emit fail");
                    ok = true; break;
                }
            }
            if (!ok) throw logic_error("dom fail");
        }
    }

    // Build prefix trees for initial missed seeds:
    // Case A: first = 1, remaining 5 from SING_MASKS
    // Case B: first = 5, remaining 5 from VALID_MASKS (split by 2nd mask i = 0..10 into 11 tiny trees!)
    Graph base{{18, 5, 10, 20, 9, 0}};
    InitNode init_sing;
    {
        vector<int> ch = {1};
        init_sing = build_init_tree(base.add(1 + 32), SING_MASKS, 5, 0, ch, live0_set);
    }
    vector<InitNode> init_pairs(VALID_MASKS.size());
    for (size_t i = 0; i < VALID_MASKS.size(); ++i) {
        vector<int> ch = {5, VALID_MASKS[i]};
        init_pairs[i] = build_init_tree(base.add(5 + 32).add(VALID_MASKS[i] + 32), VALID_MASKS, 4, (int)i, ch, live0_set);
    }

    ofstream os(out_path);
    auto write_seed_list = [&](const vector<vector<int>> &v) {
        os << "[";
        for (size_t i = 0; i < v.size(); ++i) {
            if (i) os << ",";
            os << "[";
            for (size_t j = 0; j < v[i].size(); ++j) { if (j) os << ","; os << v[i][j]; }
            os << "]";
        }
        os << "]";
    };

    os << "private def liveSeeds : ℕ → List (List ℕ)\n";
    for (size_t r = 0; r < rounds.size(); ++r) {
        os << "  | " << r << " => "; write_seed_list(rounds[r].live_before); os << "\n";
    }
    os << "  | _ => []\n\n";

    os << "private def initSingCert : InitCert :=\n  "; write_init_lean(os, init_sing); os << "\n\n";
    for (size_t i = 0; i < VALID_MASKS.size(); ++i) {
        os << "private def initPairCert" << i << " : InitCert :=\n  "; write_init_lean(os, init_pairs[i]); os << "\n\n";
    }

    os << "private def initTreesDom : List ℕ := [\n";
    for (size_t i = 0; i < dead_dom_trees.size(); ++i) {
        if (i) os << (i % 8 == 0 ? ",\n  " : ","); else os << "  ";
        os << "0x" << hex << dead_dom_trees[i] << dec;
    }
    os << "\n]\n\n";

    os << "private def domSurvSeeds : List (List ℕ) := ";
    { vector<vector<int>> ds; for (auto &a : dom_cases) ds.push_back(a.seed); write_seed_list(ds); }
    os << "\n\n";

    // Rounds 0..6 are all tiny (<= 31 asks total per round!): emit directly as roundCerts0..6
    for (size_t r = 0; r < 7; ++r) {
        os << "private def roundCerts" << r << " : List (List ℕ × Cert) := [\n";
        for (size_t k = 0; k < rounds[r].settled.size(); ++k) {
            int idx = rounds[r].settled[k];
            if (k) os << ",\n";
            os << "  ([";
            for (size_t j = 0; j < 6; ++j) { if (j) os << ","; os << missed_cases[idx].seed[j]; }
            os << "], ";
            write_cert_inline(os, missed_cases[idx].cert);
            os << ")";
        }
        os << "\n]\n\n";
    }

    // Round 7 (2 big seeds) and domCert0..4: emit with piecewise splitting (<= 22 asks per theorem)!
    SplitEmitter se{os};
    for (size_t k = 0; k < rounds[7].settled.size(); ++k) {
        int idx = rounds[7].settled[k];
        ostringstream s_lit;
        s_lit << "[";
        for (size_t j = 0; j < 6; ++j) { if (j) s_lit << ","; s_lit << missed_cases[idx].seed[j]; }
        s_lit << "]";
        se.emit_split_tree("r7Cert" + to_string(k), "r7_" + to_string(k) + "_ok",
                           false, "(liveSeeds 7)", 10, "seedRowsMissed " + s_lit.str(), 12,
                           missed_cases[idx].cert, 40);
    }
    os << "private def roundCerts7 : List (List ℕ × Cert) := [\n";
    for (size_t k = 0; k < rounds[7].settled.size(); ++k) {
        int idx = rounds[7].settled[k];
        if (k) os << ",\n";
        os << "  ([";
        for (size_t j = 0; j < 6; ++j) { if (j) os << ","; os << missed_cases[idx].seed[j]; }
        os << "], r7Cert" << k << ")";
    }
    os << "\n]\n\n";

    for (size_t i = 0; i < dom_cases.size(); ++i) {
        se.emit_split_tree("domCert" + to_string(i), "dom" + to_string(i) + "_ok",
                           true, "[]", 10, "seedRowsDom (domSurvSeeds.getD " + to_string(i) + " [])", 11,
                           dom_cases[i].cert, 40);
    }

    os.close();
    ifstream chk(out_path, ios::binary | ios::ate);
    cout << "WROTE " << out_path << " (" << chk.tellg() << " bytes), split sub-defs=" << se.def_count << "\n";
}
