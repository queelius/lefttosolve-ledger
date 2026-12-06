#include <bits/stdc++.h>
using namespace std;

using i64 = long long;
struct Tile { int isDown, birth, death; };

vector<string> wits[15];

i64 igcd(i64 a, i64 b) {
    a = llabs(a); b = llabs(b);
    while (b) { i64 t = a % b; a = b; b = t; }
    return a;
}

void norm_pair(vector<i64>& r, vector<i64>& w) {
    i64 g = 0;
    for (auto x : r) g = igcd(g, x);
    for (auto x : w) g = igcd(g, x);
    if (g > 1) {
        for (auto& x : r) x /= g;
        for (auto& x : w) x /= g;
    }
}

void solve_leaf(const vector<Tile>& allTiles, int E, int target_n) {
    int m = E + 1, cols = E + 2;
    vector<vector<i64>> R(m, vector<i64>(cols, 0));
    vector<vector<i64>> W(m, vector<i64>(m, 0));
    for (int e = 0; e < m; e++) W[e][e] = 1;
    for (auto& t : allTiles) {
        if (!t.isDown && t.birth == 0) {
            R[0][t.death] += 1;
            R[0][0] -= 1;
        }
    }
    R[0][E + 1] -= 1;
    R[0][0] += 1;
    for (int e = 1; e <= E; e++) {
        for (auto& t : allTiles) {
            if (t.isDown && t.death == e) { R[e][e] += 1; R[e][t.birth] -= 1; }
            if (!t.isDown && t.birth == e) { R[e][e] += 1; R[e][t.death] -= 1; }
        }
    }
    auto origR = R;

    vector<int> piv_row(E + 1, -1);
    vector<bool> used(m, false);
    for (int col = 1; col <= E; col++) {
        int sel = -1;
        for (int r = 0; r < m; r++) {
            if (!used[r] && R[r][col] != 0) { sel = r; break; }
        }
        assert(sel != -1);
        used[sel] = true;
        if (R[sel][col] < 0) {
            for (auto& x : R[sel]) x = -x;
            for (auto& x : W[sel]) x = -x;
        }
        piv_row[col] = sel;
        i64 pv = R[sel][col];
        for (int r = 0; r < m; r++) {
            if (r == sel || R[r][col] == 0) continue;
            i64 v = R[r][col];
            i64 g = igcd(pv, v);
            i64 a = pv / g, b = v / g;
            for (int c = 0; c < cols; c++) R[r][c] = a * R[r][c] - b * R[sel][c];
            for (int c = 0; c < m; c++) W[r][c] = a * W[r][c] - b * W[sel][c];
            norm_pair(R[r], W[r]);
        }
    }

    struct SData { int isDown; i64 num, den; vector<i64> w; };
    vector<SData> sd;
    for (auto& t : allTiles) {
        auto get_k = [&](int k) -> tuple<i64, i64, vector<i64>> {
            if (k == 0) return {0, 1, vector<i64>(m, 0)};
            if (k == E + 1) return {1, 1, vector<i64>(m, 0)};
            int r = piv_row[k];
            return {-R[r][E + 1], R[r][k], W[r]};
        };
        auto [nd, dd, wd] = get_k(t.death);
        auto [nb, db, wb] = get_k(t.birth);
        i64 g = igcd(dd, db);
        i64 a = db / g, b = dd / g;
        i64 den = dd * a;
        i64 num = nd * a - nb * b;
        vector<i64> w(m);
        for (int c = 0; c < m; c++) w[c] = a * wd[c] - b * wb[c];
        sd.push_back({t.isDown, num, den, w});
    }

    int kind = -1, idx1 = -1, arg2 = -1;
    i64 D = 0;
    vector<i64> chosen_w;
    for (size_t i = 0; i < sd.size(); i++) {
        if (sd[i].num <= 0) {
            kind = 1; idx1 = (int)i; D = sd[i].den; i64 C = -sd[i].num;
            chosen_w = sd[i].w;
            i64 g = igcd(D, C);
            for (auto x : chosen_w) g = igcd(g, x);
            if (g > 1) { D /= g; C /= g; for (auto& x : chosen_w) x /= g; }
            arg2 = (int)C;
            break;
        }
    }
    if (kind == -1) {
        for (size_t i = 0; i < sd.size() && kind == -1; i++) {
            for (size_t j = i + 1; j < sd.size(); j++) {
                if (sd[i].isDown == sd[j].isDown && sd[i].num * sd[j].den == sd[j].num * sd[i].den) {
                    kind = 0; idx1 = (int)i; arg2 = (int)j;
                    i64 g = igcd(sd[i].den, sd[j].den);
                    i64 a = sd[j].den / g, b = sd[i].den / g;
                    D = sd[i].den * a;
                    chosen_w.resize(m);
                    for (int c = 0; c < m; c++) chosen_w[c] = a * sd[i].w[c] - b * sd[j].w[c];
                    i64 g2 = D;
                    for (auto x : chosen_w) g2 = igcd(g2, x);
                    if (g2 > 1) { D /= g2; for (auto& x : chosen_w) x /= g2; }
                    break;
                }
            }
        }
    }
    assert(kind != -1);

    // Self-verify single-pass tile formula!
    for (int k = 0; k < cols; k++) {
        i64 lhs = 0;
        if (k == 0) lhs += chosen_w[0];
        if (k == E + 1) lhs -= chosen_w[0];
        for (auto& t : allTiles) {
            i64 mult = t.isDown ? chosen_w[t.death] : (t.birth == 0 ? chosen_w[0] : -chosen_w[t.birth]);
            if (k == t.death) lhs += mult;
            if (k == t.birth) lhs -= mult;
        }
        i64 rhs = 0;
        if (kind == 0) {
            if (k == allTiles[idx1].death) rhs += D;
            if (k == allTiles[idx1].birth) rhs -= D;
            if (k == allTiles[arg2].death) rhs -= D;
            if (k == allTiles[arg2].birth) rhs += D;
        } else {
            if (k == allTiles[idx1].death) rhs += D;
            if (k == allTiles[idx1].birth) rhs -= D;
            if (k == E + 1) rhs += arg2;
            if (k == 0) rhs -= arg2;
        }
        assert(lhs == rhs);
    }

    // Format compact witness constructor:
    // .d i j D [w0, ...] or .p i D C [w0, ...]
    ostringstream oss;
    if (kind == 0) oss << ".d " << idx1 << " " << arg2 << " " << D << " [";
    else oss << ".p " << idx1 << " " << D << " " << arg2 << " [";
    for (int e = 0; e < m; e++) {
        if (e > 0) oss << ",";
        oss << chosen_w[e];
    }
    oss << "]";
    wits[target_n].push_back(oss.str());
}

void dfs(const vector<pair<int,int>>& F, const vector<Tile>& closed, int n_cur, int E, int min_r, int target_n) {
    int k = (int)F.size();
    if (k == 1) {
        if (n_cur == target_n) {
            vector<Tile> allTiles;
            allTiles.push_back({F[0].first, F[0].second, E + 1});
            for (auto& t : closed) allTiles.push_back(t);
            solve_leaf(allTiles, E, target_n);
        }
        return;
    }
    int rem = target_n - n_cur;
    if (rem < 1) return;
    int next_e = E + 1;
    for (int l = 0; l < k; l++) {
        for (int r = max(l, min_r); r < k; r++) {
            if (l == r && F[l].first == 0) continue;
            bool dup = false;
            for (int i = l; i <= r && !dup; i++)
                for (int j = i + 1; j <= r; j++)
                    if (F[i].first == F[j].first && F[i].second == F[j].second)
                        dup = true;
            if (dup) continue;
            int st = F[l].first, et = F[r].first;
            int min_m = (st == 0 && et == 0) ? 1 : (st != et) ? 2 : 3;
            // New closed list: dead tiles prepended in order l..r (matching dead.map ... ++ closed)
            vector<Tile> closed2;
            for (int i = l; i <= r; i++) closed2.push_back({F[i].first, F[i].second, next_e});
            for (auto& t : closed) closed2.push_back(t);

            for (int m_out = min_m; m_out <= rem; m_out += 2) {
                int new_k = k - (r - l + 1) + m_out;
                int new_rem = rem - m_out;
                if (new_k == 1 && new_rem != 0) continue;
                if (new_k > 1 && new_rem < 1) continue;
                vector<pair<int,int>> F2;
                for (int i = 0; i < l; i++) F2.push_back(F[i]);
                for (int j = 0; j < m_out; j++) F2.push_back({(st + j) & 1, next_e});
                for (int i = r + 1; i < k; i++) F2.push_back(F[i]);
                dfs(F2, closed2, n_cur + m_out, next_e, l, target_n);
            }
        }
    }
}

int main() {
    for (int n = 2; n <= 14; n++) {
        for (int u0 = 2; 2 * u0 - 1 <= n - 1; u0++) {
            int m = 2 * u0 - 1;
            vector<pair<int,int>> F;
            for (int j = 0; j < m; j++) F.push_back({j & 1, 0});
            dfs(F, {}, m, 0, 0, n);
        }
    }
    for (int n = 6; n <= 14; n++) {
        if (wits[n].empty()) continue;
        cout << "def wit" << n << " : List Wit := [\n";
        for (size_t i = 0; i < wits[n].size(); i++) {
            if (i > 0) cout << (i % 3 == 0 ? ",\n" : ",");
            cout << wits[n][i];
        }
        cout << "]\n\n";
    }
    return 0;
}
