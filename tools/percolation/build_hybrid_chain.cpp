#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Hybrid P=1 (isotropic) / P=9 (3-orbit CoM) / P=18 (6-orbit CoM x size) exact integer (D=2048=2^11)
// bootstrap chain builder from q0 = 1/2 down to 53/125 = 0.424 and 847/2000 = 0.4235 (and 4232/10000)!
// Uses exact integer nearest-rounding: sc = (s + (1LL<<54)) >> 55 (ZERO division, matches llround!).

struct Dinic {
    struct Edge { int to, rev; double cap; };
    vector<vector<Edge>> g; vector<int> level, ptr;
    Dinic(int n) : g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, double cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size()-1, 0.0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q; level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 1e-15 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    double dfs(int u, int t, double pushed) {
        if (pushed < 1e-15 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (level[e.to] == level[u] + 1 && e.cap > 1e-15) {
                double tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 1e-15) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0.0;
    }
    double max_flow(int s, int t) {
        double flow = 0;
        while (bfs(s, t)) { fill(ptr.begin(), ptr.end(), 0); while (double p = dfs(s, t, 1e18)) flow += p; }
        return flow;
    }
};
double dom5_viol(const double* mu, double q) {
    Dinic d(34); double dem = 0, pq[6], q1[6]; pq[0]=q1[0]=1;
    for (int i=1;i<=5;++i){pq[i]=pq[i-1]*q; q1[i]=q1[i-1]*(1-q);}
    for (int m=0;m<32;++m) {
        int pc = __builtin_popcount(m); double diff = mu[m] - pq[pc]*q1[5-pc];
        if (diff > 0) d.add_edge(32, m, diff);
        else if (diff < 0) { d.add_edge(m, 33, -diff); dem += -diff; }
        for (int i=0;i<5;++i) if (m & (1<<i)) d.add_edge(m, m^(1<<i), 10.0);
    }
    return dem - d.max_flow(32, 33);
}
bool dom5(const double* mu, double q) { return dom5_viol(mu, q) < 1e-11; }
double max_q5(const double* mu) {
    double lo = 0, hi = 1;
    for (int it=0;it<30;++it) { double mid=0.5*(lo+hi); if (dom5(mu, mid)) lo=mid; else hi=mid; }
    return lo;
}
pair<int,int> d4_pt(int g, int y, int z) {
    if (g & 4) y = 2 - y;
    for (int k=0;k<(g&3);++k) { int ty=z, tz=2-y; y=ty; z=tz; }
    return {y, z};
}
int d4_mask(int g, int mask) {
    int r = 0;
    for (int y=0;y<3;++y) for (int z=0;z<3;++z) if (mask & (1<<(y*3+z))) { auto [ny, nz] = d4_pt(g, y, z); r |= 1 << (ny*3 + nz); }
    return r;
}
int d4_face(int g, int f) {
    if (f == 0) return 0;
    int y = (f==1)?0:(f==2)?2:1, z = (f==3)?0:(f==4)?2:1;
    auto [ny, nz] = d4_pt(g, y, z);
    return (ny==0)?1:(ny==2)?2:(nz==0)?3:4;
}
int d4_ch(int g, int ch) {
    int r = 0; for (int f=0;f<5;++f) if (ch & (1<<f)) r |= 1 << d4_face(g, f); return r;
}
int pat18(int m) {
    int sy = __builtin_popcount(m & 0b000000111) - __builtin_popcount(m & 0b111000000);
    int sz = __builtin_popcount(m & 0b001001001) - __builtin_popcount(m & 0b100100100);
    int s1 = (sy > 0) ? 1 : (sy < 0 ? -1 : 0), s2 = (sz > 0) ? 1 : (sz < 0 ? -1 : 0);
    return ((__builtin_popcount(m) >= 4) ? 9 : 0) + (s1 + 1) * 3 + (s2 + 1);
}
int pat9(int m) {
    int sy = __builtin_popcount(m & 0b000000111) - __builtin_popcount(m & 0b111000000);
    int sz = __builtin_popcount(m & 0b001001001) - __builtin_popcount(m & 0b100100100);
    int s1 = (sy > 0) ? 1 : (sy < 0 ? -1 : 0), s2 = (sz > 0) ? 1 : (sz < 0 ? -1 : 0);
    return (s1 + 1) * 3 + (s2 + 1);
}

int main() {
    int g_inv[8], d4_ch_tbl[8][32];
    for (int g=0;g<8;++g) {
        for (int ch=0;ch<32;++ch) d4_ch_tbl[g][ch] = d4_ch(g, ch);
        for (int h=0;h<8;++h) {
            bool ok = true;
            for (int y=0;y<3;++y) for (int z=0;z<3;++z) { auto [y1,z1]=d4_pt(g,y,z); auto [y2,z2]=d4_pt(h,y1,z1); if (y2!=y||z2!=z) ok=false; }
            if (ok) g_inv[g] = h;
        }
    }

    int rep9[9]; memset(rep9, -1, sizeof(rep9));
    for (int m=1;m<512;++m) if (rep9[pat9(m)] < 0) rep9[pat9(m)] = m;
    int d4_p9[8][9];
    for (int g=0;g<8;++g) for (int pt=0;pt<9;++pt) d4_p9[g][pt] = pat9(d4_mask(g, rep9[pt]));
    const int orb9_rep[3] = {4, 7, 8};
    int orb9_of[9], g9_from[9];
    for (int pt=0;pt<9;++pt) for (int o=0;o<3;++o) for (int g=0;g<8;++g)
        if (d4_p9[g][orb9_rep[o]] == pt) { orb9_of[pt] = o; g9_from[pt] = g; }

    int rep18[18]; memset(rep18, -1, sizeof(rep18));
    for (int m=1;m<512;++m) if (rep18[pat18(m)] < 0) rep18[pat18(m)] = m;
    int d4_p18[8][18];
    for (int g=0;g<8;++g) for (int pt=0;pt<18;++pt) d4_p18[g][pt] = pat18(d4_mask(g, rep18[pt]));
    const int orb18_rep[6] = {4, 7, 8, 13, 16, 17};
    int orb18_of[18], g18_from[18];
    for (int pt=0;pt<18;++pt) for (int o=0;o<6;++o) for (int g=0;g<8;++g)
        if (d4_p18[g][orb18_rep[o]] == pt) { orb18_of[pt] = o; g18_from[pt] = g; }

    int canon[512], cid[512], ncls = 0; vector<int> cls_rep;
    for (int m=0;m<512;++m) {
        int best = m; for (int g=0;g<8;++g) best = min(best, d4_mask(g, m));
        canon[m] = best; if (best == m) { cid[m] = ncls++; cls_rep.push_back(m); }
    }
    for (int m=0;m<512;++m) cid[m] = cid[canon[m]];

    vector<tuple<int,int,int>> orbits; vector<uint8_t> vis(512*512, 0);
    for (int p0=0;p0<512;++p0) for (int p1=0;p1<512;++p1) {
        if (vis[p0*512+p1]) continue;
        int mult = 0;
        for (int g=0;g<8;++g) { int q0=d4_mask(g,p0), q1=d4_mask(g,p1); if (!vis[q0*512+q1]) { vis[q0*512+q1]=1; mult++; } }
        orbits.push_back({p0, p1, mult});
    }
    int adj[27] = {0}, ex_bit[5][27]; memset(ex_bit, 0, sizeof(ex_bit));
    for (int x=0;x<3;++x) for (int y=0;y<3;++y) for (int z=0;z<3;++z) {
        int u = x*9 + y*3 + z;
        if (x>0) adj[u] |= 1<<((x-1)*9+y*3+z); if (x<2) adj[u] |= 1<<((x+1)*9+y*3+z);
        if (y>0) adj[u] |= 1<<(x*9+(y-1)*3+z); if (y<2) adj[u] |= 1<<(x*9+(y+1)*3+z);
        if (z>0) adj[u] |= 1<<(x*9+y*3+(z-1)); if (z<2) adj[u] |= 1<<(x*9+y*3+(z+1));
        if (x==2) ex_bit[0][u] = 1<<(y*3+z); if (y==0) ex_bit[1][u] = 1<<(x*3+z);
        if (y==2) ex_bit[2][u] = 1<<(x*3+z); if (z==0) ex_bit[3][u] = 1<<(x*3+y); if (z==2) ex_bit[4][u] = 1<<(x*3+y);
    }

    // Proven integer v tables (scaled to <= 160 so 160 * 2^55 = 5.76e18 < INT64_MAX!)
    int v1_orb[1][32] = {
        {0,152,16,154,16,154,32,156,16,154,27,156,27,156,34,159,16,154,27,156,27,156,34,159,32,156,34,159,34,159,36,160}
    };
    int v9_orb[3][32] = {
        {0,146,14,150,14,150,26,154,14,150,24,154,24,154,30,158,14,150,24,154,24,154,30,158,26,154,30,158,30,158,34,160},
        {0,150,12,150,88,156,94,156,14,152,18,154,94,158,96,158,14,152,18,154,94,158,96,158,48,154,48,154,98,160,98,160},
        {0,150,6,150,68,154,74,154,6,150,8,150,68,154,74,154,68,154,68,154,88,158,88,160,74,154,74,154,88,160,88,160}
    };
    int v18_orb[6][32] = {
        {0,152,16,154,16,154,32,156,16,154,27,156,27,156,34,159,16,154,27,156,27,156,34,159,32,156,34,159,34,159,36,160},
        {0,155,16,155,98,158,107,158,19,156,23,157,105,159,108,159,19,156,23,157,105,159,108,159,64,157,64,157,109,160,109,160},
        {0,155,4,155,96,157,104,157,4,155,5,155,96,157,104,157,96,157,96,157,115,159,115,160,104,157,104,157,115,160,115,160},
        {0,152,17,154,17,154,24,156,17,154,22,156,22,156,25,159,17,154,22,156,22,156,25,159,24,156,25,159,25,159,28,160},
        {0,154,14,154,72,158,80,158,17,155,20,156,79,159,81,159,17,155,20,156,79,159,81,159,46,157,46,157,82,160,82,160},
        {0,155,7,155,66,157,74,157,7,155,9,155,67,157,74,157,66,157,67,157,85,159,85,160,74,157,74,157,85,160,85,160}
    };

    const int SM = 160, NT = 32;
    const int64_t D = 2048; // 2^11
    const int64_t HALF_D5 = 1LL << 54;
    const size_t MAX_PS = (size_t)18 * 512 * (SM + 1);
    vector<vector<double>> lp_all(NT, vector<double>(MAX_PS, 0.0)), lmu_all(NT, vector<double>(MAX_PS * 32, 0.0));
    vector<double> p_sc(MAX_PS), mu_sc(MAX_PS * 32);

    struct LinkResult { int P, pn, pd, qn, qd; bool ok; double min_q, min_rm, root; vector<int64_t> R; vector<int> tau; };

    auto solve = [&](int P, int pn, int pd, int qn, int qd) -> LinkResult {
        double p = (double)pn / pd, q = (double)qn / qd;
        double q_search = q + 0.000025;
        int v_pat[18][32];
        if (P == 1) {
            for (int ch=0;ch<32;++ch) v_pat[0][ch] = v1_orb[0][ch];
        } else if (P == 9) {
            for (int pt=0;pt<9;++pt) {
                int o = orb9_of[pt], g = g9_from[pt];
                for (int ch=0;ch<32;++ch) v_pat[pt][d4_ch_tbl[g][ch]] = v9_orb[o][ch];
            }
        } else {
            for (int pt=0;pt<18;++pt) {
                int o = orb18_of[pt], g = g18_from[pt];
                for (int ch=0;ch<32;++ch) v_pat[pt][d4_ch_tbl[g][ch]] = v18_orb[o][ch];
            }
        }
        size_t N_PS = (size_t)P * 512 * (SM + 1);
        double pw[28], qw[28]; pw[0]=qw[0]=1;
        for (int i=1;i<=27;++i){pw[i]=pw[i-1]*p; qw[i]=qw[i-1]*(1-p);}

        // DIRECT MONOTONE EXACT INT64 (D=2048, exact round-to-nearest >>55) TARSKI!
        vector<int64_t> R(ncls, D); R[0] = 0;
        vector<int> tau_ans(ncls, SM + 1);
        double final_rm = -1, final_mq = 0; bool ok = false;

        for (int it = 0; it < 65; ++it) {
            #pragma omp parallel num_threads(NT)
            {
                int tid = omp_get_thread_num();
                auto& lp = lp_all[tid]; auto& lmu = lmu_all[tid];
                fill(lp.begin(), lp.begin() + N_PS, 0.0);
                fill(lmu.begin(), lmu.begin() + N_PS * 32, 0.0);
                #pragma omp for schedule(dynamic, 64)
                for (size_t oi = 0; oi < orbits.size(); ++oi) {
                    auto [p0, p1, mult] = orbits[oi];
                    int pc01 = __builtin_popcount(p0) + __builtin_popcount(p1);
                    for (int p2 = 0; p2 < 512; ++p2) {
                        int cfg = p0 | (p1 << 9) | (p2 << 18);
                        int pc = pc01 + __builtin_popcount(p2);
                        double prob = mult * pw[pc] * qw[27 - pc];
                        int rem = cfg, rel_em[6], rel_ex[6][5], nr = 0;
                        while (rem & 511) {
                            int s0 = __builtin_ctz(rem & 511); int c = 1 << s0, fr = c;
                            while (fr) { int u = __builtin_ctz(fr); fr ^= (1<<u); int nx = (adj[u]&cfg)&~c; c|=nx; fr|=nx; }
                            rem ^= c; rel_em[nr] = c & 511;
                            for (int f=0;f<5;++f) { int em = 0, tmp = c; while (tmp) { int u=__builtin_ctz(tmp); tmp^=(1<<u); em|=ex_bit[f][u]; } rel_ex[nr][f] = em; }
                            nr++;
                        }
                        if (!nr) continue;
                        for (int J = 1; J < (1 << nr); ++J) {
                            int cf[5];
                            for (int f=0;f<5;++f) { int em = 0; for (int b=0;b<nr;++b) if (J & (1<<b)) em |= rel_ex[b][f]; cf[f] = cid[em]; }
                            int64_t pint[32]; pint[0] = 1; int sz = 1;
                            for (int f=0;f<5;++f) { int64_t a = R[cf[f]], b1 = D - a; for (int m=0;m<sz;++m) { pint[m+sz]=pint[m]*a; pint[m]*=b1; } sz<<=1; }
                            int scs[18];
                            for (int pt=0;pt<P;++pt) {
                                int64_t s = 0;
                                for (int ch=1;ch<32;++ch) s += (int64_t)v_pat[pt][ch] * pint[ch];
                                scs[pt] = (int)((s + HALF_D5) >> 55);
                            }
                            double dist[32], invD5 = prob / (double)(1LL << 55);
                            for (int ch=0;ch<32;++ch) dist[ch] = invD5 * (double)pint[ch];
                            for (int I = J; ; I = (I - 1) & J) {
                                int forb = 0; for (int b=0;b<nr;++b) if (!(I & (1<<b))) forb |= rel_em[b];
                                int sup = 511 & ~forb; double sgn = (__builtin_popcount(J ^ I) & 1) ? -1.0 : 1.0; double v = sgn * prob;
                                for (int pt=0;pt<P;++pt) {
                                    size_t idx = ((size_t)pt*512 + sup)*(SM+1) + scs[pt];
                                    lp[idx] += v; double* dst = &lmu[idx * 32];
                                    for (int ch=0;ch<32;++ch) dst[ch] += sgn * dist[ch];
                                }
                                if (I == 0) break;
                            }
                        }
                    }
                }
            }
            #pragma omp parallel for num_threads(P) schedule(static)
            for (int pt=0;pt<P;++pt) {
                size_t start = (size_t)pt * 512 * (SM + 1), len = (size_t)512 * (SM + 1);
                for (size_t j=0;j<len;++j) {
                    double s = 0.0; for (int t=0;t<NT;++t) s += lp_all[t][start + j]; p_sc[start + j] = s;
                    double* dst = &mu_sc[(start + j) * 32]; for (int ch=0;ch<32;++ch) dst[ch] = 0.0;
                    for (int t=0;t<NT;++t) { const double* src = &lmu_all[t][(start + j) * 32]; for (int ch=0;ch<32;++ch) dst[ch] += src[ch]; }
                }
                for (int i=0;i<9;++i) for (int m=0;m<512;++m) if (!(m & (1<<i))) {
                    size_t b0 = ((size_t)pt*512 + m)*(SM+1), b1 = ((size_t)pt*512 + (m|(1<<i)))*(SM+1);
                    for (int sc=0;sc<=SM;++sc) {
                        p_sc[b0+sc] += p_sc[b1+sc];
                        double* d0 = &mu_sc[(b0+sc)*32]; double* d1 = &mu_sc[(b1+sc)*32];
                        for (int ch=0;ch<32;++ch) d0[ch] += d1[ch];
                    }
                }
            }

            vector<int64_t> R_next(ncls, 0);
            vector<int> tau_next(ncls, SM + 1);
            double min_r_m = 1.0, min_q = 1.0;
            int n_drop = 0;
            for (int c=1;c<ncls;++c) {
                int mr = cls_rep[c];
                int pr = (P == 1) ? 0 : ((P == 9) ? pat9(mr) : pat18(mr));
                double cp[SM+1] = {0}, cm[SM+1][32]; memset(cm, 0, sizeof(cm));
                for (int g=0;g<8;++g) {
                    int m_src = d4_mask(g_inv[g], mr);
                    int p_src = (P == 1) ? 0 : ((P == 9) ? d4_p9[g_inv[g]][pr] : d4_p18[g_inv[g]][pr]);
                    size_t base = ((size_t)p_src*512 + m_src)*(SM+1);
                    for (int sc=0;sc<=SM;++sc) {
                        cp[sc] += p_sc[base+sc] / 8.0;
                        const double* src = &mu_sc[(base+sc)*32];
                        for (int ch=0;ch<32;++ch) cm[sc][d4_ch_tbl[g][ch]] += src[ch] / 8.0;
                    }
                }
                double sp = 0, smu[32] = {0};
                int best_t = SM + 1; double best_r = 0.0;
                for (int sc = SM; sc >= 1; --sc) {
                    sp += cp[sc];
                    for (int ch=0;ch<32;++ch) smu[ch] += cm[sc][ch];
                    if (sp < 1e-12) continue;
                    double cond[32];
                    for (int ch=0;ch<32;++ch) cond[ch] = max(0.0, smu[ch] / sp);
                    if (dom5(cond, q_search)) { best_t = sc; best_r = sp; }
                }
                tau_next[c] = best_t;
                int64_t rn = max((int64_t)0, (int64_t)floor((best_r - 2e-5) * (double)D));
                R_next[c] = min(R[c], rn);
                if (R_next[c] < R[c]) n_drop++;
                if (R[c] > 0 && best_t <= SM) {
                    min_r_m = min(min_r_m, best_r - (double)R[c]/D);
                    double sp1 = 0, smu1[32] = {0};
                    for (int sc = best_t; sc <= SM; ++sc) { sp1 += cp[sc]; for (int ch=0;ch<32;++ch) smu1[ch] += cm[sc][ch]; }
                    double c1[32]; for (int ch=0;ch<32;++ch) c1[ch] = max(0.0, smu1[ch] / sp1);
                    min_q = min(min_q, max_q5(c1));
                }
            }
            if (n_drop == 0 && (double)R[cid[511]]/D >= q) {
                ok = true; tau_ans = tau_next; final_rm = min_r_m; final_mq = min_q;
                cout << "PASS [P=" << setw(2) << P << "] " << pn << "/" << pd << " (" << fixed << setprecision(5) << p
                     << ") -> " << qn << "/" << qd << " (" << q << ") it=" << it
                     << " root=" << (double)R[cid[511]]/D << " rm=" << setprecision(6) << min_r_m
                     << " mq=" << min_q << endl;
                break;
            }
            R = R_next;
            if ((double)R[cid[511]] / D < q) {
                cout << "FAIL [P=" << setw(2) << P << "] " << pn << "/" << pd << " -> " << qn << "/" << qd
                     << " it=" << it << " root=" << (double)R[cid[511]]/D << endl;
                break;
            }
        }
        return {P, pn, pd, qn, qd, ok, final_mq, final_rm, (double)R[cid[511]]/D, R, tau_ans};
    };

    // Hybrid chain: P=1 for easy upper links, P=9 down to 53/125=0.424, then P=18 down to 0.4235 / 0.4232!
    vector<tuple<int,int,int,int,int>> plan = {
        {18, 847, 2000, 849, 2000},
        {1,  11,   25,   23,   50},      // 0.440  -> 0.460 (P=1)
        {1,  433, 1000,  11,   25},      // 0.433  -> 0.440 (P=1)
        {9,  107,  250, 433, 1000},      // 0.428  -> 0.433 (P=9)
        {9,  851, 2000, 107,  250},      // 0.4255 -> 0.428 (P=9)
        {9,  849, 2000, 851, 2000},      // 0.4245 -> 0.4255 (P=9)
        {9,   53,  125, 849, 2000},      // 0.4240 -> 0.4245 (P=9)
        {18, 847, 2000,  53,  125},      // 0.4235 -> 0.4240 (P=18)
        {18, 2116,5000, 847, 2000},      // 0.4232 -> 0.4235 (P=18)
    };
    vector<LinkResult> res;
    for (auto [P, pn, pd, qn, qd] : plan) res.push_back(solve(P, pn, pd, qn, qd));

    ofstream out("cert_hybrid.json");
    out << "{\n  \"D\": " << D << ",\n  \"SM\": " << SM << ",\n  \"v1_orb\": [[";
    for (int ch=0;ch<32;++ch) out << v1_orb[0][ch] << (ch<31?",":"");
    out << "]],\n  \"v9_orb\": [\n";
    for (int o=0;o<3;++o) { out << "    ["; for (int ch=0;ch<32;++ch) out << v9_orb[o][ch] << (ch<31?",":""); out << "]" << (o<2?",":"") << "\n"; }
    out << "  ],\n  \"v18_orb\": [\n";
    for (int o=0;o<6;++o) { out << "    ["; for (int ch=0;ch<32;++ch) out << v18_orb[o][ch] << (ch<31?",":""); out << "]" << (o<5?",":"") << "\n"; }
    out << "  ],\n  \"links\": [\n";
    for (size_t i=0;i<res.size();++i) {
        auto &c = res[i];
        out << "    {\"P\": " << c.P << ", \"p\": [" << c.pn << "," << c.pd << "], \"q\": [" << c.qn << "," << c.qd
            << "], \"ok\": " << (c.ok?"true":"false") << ", \"min_q\": " << fixed << setprecision(7) << c.min_q
            << ", \"min_rm\": " << c.min_rm << ", \"R\": [";
        for (int k=0;k<ncls;++k) out << c.R[k] << (k+1<ncls?",":"");
        out << "], \"tau\": [";
        for (int k=0;k<ncls;++k) out << c.tau[k] << (k+1<ncls?",":"");
        out << "]}" << (i+1<res.size()?",":"") << "\n";
    }
    out << "  ]\n}\n";
    out.close();
    return 0;
}
