// See paper/roots-of-unity.tex, Theorem 8.
// Unital endpoint ETF of degree p (N = p = d^2-d+1 prime): X in F_p^d/diag, |X| = p, all differences are ordered planar
// difference sets (PDS).  X is linear (Singer type) iff X = F_p x.
// (A) all PDS in Z_p fixed by the multiplier l (multiplier theorem: every translation class contains exactly one).
// (B) x = one representative per class under F_p^* (fixed order).  All "partners" y: ordered tuples mod constants with
//     y and z = x - y PDS.  The set of y is some fixed PDS Dy, the set of z is Dz + t.  So x_a = y_a + z_a is a perfect
//     matching: each x_a written as (element of Dy) + (element of Dz + t), every element used once.
//     For each (Dy, Dz): bucket the triples (a,i,k) by t = x_a - Dy[i] - Dz[k], then solve the matching for each t.
// (C) for each nontrivial partner y (not in F_p x): N(y) = #{ z in partners u F_p^* x : z - y PDS }.
//     A nonlinear X containing 0, x, y needs p-3 further points, all in N(y).
// usage: prime-roots-check p l   (p = d^2-d+1 prime, l a prime divisor of d-1)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int p, d, l;
vector<vector<int>> orbits, pds;
vector<int> cur; vector<char> usedDiff;
void recA(int start, int need) {
    if (need == 0) { pds.push_back(cur); return; }
    for (int o = start; o < (int)orbits.size(); o++) {
        if ((int)orbits[o].size() > need) continue;
        vector<int> added; bool ok = true; size_t base = cur.size();
        for (int g : orbits[o]) {
            for (int h : cur) {
                int a = ((g - h) % p + p) % p, b = (p - a) % p;
                if (a == 0 || usedDiff[a] || usedDiff[b]) { ok = false; break; }
                usedDiff[a] = usedDiff[b] = 1; added.push_back(a); added.push_back(b);
            }
            if (!ok) break;
            cur.push_back(g);
        }
        if (ok) recA(o + 1, need - (int)orbits[o].size());
        cur.resize(base);
        for (int a : added) usedDiff[a] = 0;
    }
}
bool isPDS(const vector<int>& z) {
    static vector<char> u; u.assign(p, 0);
    for (int a = 0; a < d; a++) for (int b = 0; b < d; b++) if (a != b) {
        int e = ((z[a] - z[b]) % p + p) % p; if (e == 0 || u[e]) return false; u[e] = 1;
    }
    return true;
}
long long modpow(long long b, long long e) { long long r = 1; b %= p; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r; }
bool proportional(const vector<int>& y, const vector<int>& x) { // y = c x + const ?
    long long dx = ((x[1] - x[0]) % p + p) % p, dy = ((y[1] - y[0]) % p + p) % p;
    long long c = dy * modpow(dx, p - 2) % p;
    for (int a = 0; a < d; a++) if ((((long long)(y[a] - y[0]) - c * (x[a] - x[0])) % p + p) % p != 0) return false;
    return true;
}
// matching
struct Opt { int a, i, k; };
vector<vector<pair<int,int>>> optA; vector<char> usedI, usedK; vector<int> selI; vector<vector<int>> T; const vector<int>* DY;
vector<int> orderA;
void match(int pos) {
    if (pos == d) { vector<int> y(d); for (int a = 0; a < d; a++) y[a] = (*DY)[selI[a]]; T.push_back(y); return; }
    int a = orderA[pos];
    for (auto& o : optA[a]) if (!usedI[o.first] && !usedK[o.second]) {
        usedI[o.first] = usedK[o.second] = 1; selI[a] = o.first; match(pos + 1); usedI[o.first] = usedK[o.second] = 0;
    }
}
int main(int argc, char** argv) {
    p = atoi(argv[1]); l = atoi(argv[2]);
    d = 1; while (d * d - d + 1 < p) d++;
    if (d * d - d + 1 != p) { printf("bad p\n"); return 1; }
    vector<char> seen(p, 0);
    for (int g = 0; g < p; g++) if (!seen[g]) { vector<int> o; int h = g; do { o.push_back(h); seen[h] = 1; h = (int)((long long)h * l % p); } while (h != g); orbits.push_back(o); }
    usedDiff.assign(p, 0); recA(0, d);
    printf("p=%d d=%d multiplier %d: orbits %d, PDS fixed by the multiplier: %d\n", p, d, l, (int)orbits.size(), (int)pds.size()); fflush(stdout);
    vector<vector<int>> S; for (auto v : pds) { sort(v.begin(), v.end()); S.push_back(v); }
    vector<char> done(S.size(), 0); vector<int> reps;
    for (size_t i = 0; i < S.size(); i++) if (!done[i]) {
        reps.push_back((int)i);
        for (int c = 1; c < p; c++) { vector<int> w; for (int g : S[i]) w.push_back((int)((long long)g * c % p)); sort(w.begin(), w.end());
            for (size_t j = 0; j < S.size(); j++) if (!done[j] && S[j] == w) done[j] = 1; }
    }
    printf("classes under multiplication by F_p^*: %d\n", (int)reps.size()); fflush(stdout);
    int nS = (int)S.size();
    for (int r : reps) {
        const vector<int>& X0 = S[r]; T.clear();
        vector<vector<Opt>> bucket(p);
        vector<int> cover(p); vector<int> lastA(p);
        long long matchCalls = 0;
        for (int jy = 0; jy < nS; jy++) for (int jz = 0; jz < nS; jz++) {
            const vector<int>& Dy = S[jy]; const vector<int>& Dz = S[jz]; DY = &Dy;
            for (int t = 0; t < p; t++) bucket[t].clear();
            for (int a = 0; a < d; a++) for (int i = 0; i < d; i++) { int v = ((X0[a] - Dy[i]) % p + p) % p;
                for (int k = 0; k < d; k++) { int t = v - Dz[k]; if (t < 0) t += p; bucket[t].push_back({a, i, k}); } }
            for (int t = 0; t < p; t++) {
                if ((int)bucket[t].size() < d) continue;
                optA.assign(d, {});
                for (auto& o : bucket[t]) optA[o.a].push_back({o.i, o.k});
                bool all = true; for (int a = 0; a < d; a++) if (optA[a].empty()) { all = false; break; }
                if (!all) continue;
                orderA.resize(d); for (int a = 0; a < d; a++) orderA[a] = a;
                sort(orderA.begin(), orderA.end(), [&](int a, int b) { return optA[a].size() < optA[b].size(); });
                usedI.assign(d, 0); usedK.assign(d, 0); selI.assign(d, 0); matchCalls++;
                match(0);
            }
        }
        long long trivial = 0; vector<vector<int>> NT;
        for (auto& y : T) {
            vector<int> z(d); for (int a = 0; a < d; a++) z[a] = ((X0[a] - y[a]) % p + p) % p;
            if (!isPDS(y) || !isPDS(z)) { printf("BUG\n"); return 1; }
            if (proportional(y, X0)) trivial++; else NT.push_back(y);
        }
        printf("rep %d: partners y: total %d, proportional to x: %lld (expected p-2 = %d), nontrivial: %d (matching problems solved: %lld)\n",
               r, (int)T.size(), trivial, p - 2, (int)NT.size(), matchCalls); fflush(stdout);
        vector<vector<int>> C = NT;
        for (int c = 2; c < p; c++) { vector<int> w(d); for (int a = 0; a < d; a++) w[a] = (int)((long long)X0[a] * c % p); C.push_back(w); }
        int maxN = 0;
        for (auto& y : NT) { int cnt = 0; vector<int> z(d);
            for (auto& w : C) { for (int a = 0; a < d; a++) z[a] = ((w[a] - y[a]) % p + p) % p; if (isPDS(z)) cnt++; }
            maxN = max(maxN, cnt); }
        printf("   max |N(y)| over nontrivial y: %d (a nonlinear X through 0,x,y needs >= p-3 = %d)  => %s\n", maxN, p - 3,
               maxN < p - 3 ? "every X containing 0 and x is linear" : "NOT EXCLUDED");
        fflush(stdout);
    }
    return 0;
}
