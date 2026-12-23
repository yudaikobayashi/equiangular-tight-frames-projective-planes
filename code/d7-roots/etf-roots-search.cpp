// Search for endpoint ETFs (N = d^2-d+1 equiangular vectors in C^d) whose entries,
// in the flat basis, are m-th roots of unity.
//
// Model. G = Z_m^d / Z_m*(1,...,1). For s in G let alpha(s) = sum_a zeta_m^{s_a}.
// S = { s in G : |alpha(s)|^2 = d-1 }. A solution is a set X of N points of G with 0 in X
// and all differences in S (a clique in the Cayley graph Cay(G,S)); by the Welch bound
// equiangularity forces tightness, so cliques of size N are exactly the ETFs.
//
// Exactness. Membership in S is first screened in floating point and then proved
// exactly: gamma = alpha*conj(alpha) - (d-1) is an algebraic integer of Q(zeta_m) with
// all conjugates of absolute value <= N. We reduce it modulo k primes q_j = 1 (mod m)
// (zeta_m -> an element of order m in F_q). If gamma = 0 mod all of them and
// q_1*...*q_k > N^phi(m), then the norm of gamma is divisible by q_1*...*q_k and has
// absolute value <= N^phi(m), so gamma = 0. Conversely gamma = 0 gives 0 mod every q.
//
// Enumeration. S is a union of orbits of Sym(d) x (translations, which act trivially).
// We enumerate multisets 0 = s_0 <= s_1 <= ... <= s_{d-1} < m (every multiset modulo
// translation has such a representative), the last entry being solved from the
// partial sum, with the pruning | |P| - sqrt(d-1) | <= (number of entries left).
//
// Test. The group Sym(d) x (Z/m)^* fixes 0 and preserves S. For every orbit
// representative r of S under it, any solution containing 0 can be moved to one
// containing 0 and r. Then X \ {0,r} is a clique of size N-2 in the graph on
// V(r) = { s in S : s - r in S, s != r } (edges: difference in S), so it lies in the
// (N-3)-core of that graph. If all these cores are empty there is no solution.
// Otherwise all (N-2)-cliques in the core are listed and each solution is tested for
// being a subgroup of G.
//
// usage: etf-roots-search d m [maxsol]
// optional environment: DUMP_CLASSES=file writes the Sym(d) x translation classes of S;
//                       DUMP_ONLY=1 stops after that (used by check-12p.py).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef __uint128_t u128;

static int d, m, N;
static vector<u64> mpow;  // m^i

// ---------- modular arithmetic ----------
static u64 mulmod(u64 a, u64 b, u64 q) { return (u128)a * b % q; }
static u64 powmod(u64 a, u64 e, u64 q) {
    u64 r = 1; a %= q;
    while (e) { if (e & 1) r = mulmod(r, a, q); a = mulmod(a, a, q); e >>= 1; }
    return r;
}
static bool isPrime(u64 n) {  // deterministic Miller-Rabin for 64-bit n
    if (n < 2) return false;
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) if (n % p == 0) return n == p;
    u64 dd = n - 1; int s = 0;
    while (!(dd & 1)) { dd >>= 1; s++; }
    for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        u64 x = powmod(a, dd, n);
        if (x == 1 || x == n - 1) continue;
        bool ok = false;
        for (int i = 1; i < s; i++) { x = mulmod(x, x, n); if (x == n - 1) { ok = true; break; } }
        if (!ok) return false;
    }
    return true;
}
struct ModPrime { u64 q; vector<u64> pw; };  // pw[k] = omega^k, omega of order m
static vector<ModPrime> primes;

static void setupPrimes() {
    int phi = 0;
    for (int k = 1; k <= m; k++) if (std::gcd(k, m) == 1) phi++;
    double needBits = phi * log2((double)N) + 1;
    vector<int> pf;
    for (int t = m, p = 2; t > 1; p++) if (t % p == 0) { pf.push_back(p); while (t % p == 0) t /= p; }
    double bits = 0;
    u64 j = ((1ULL << 61) / m);
    while (bits < needBits) {
        u64 q = j * m + 1; j--;
        if (!isPrime(q)) continue;
        u64 omega = 0;
        for (u64 g = 2;; g++) {
            u64 w = powmod(g, (q - 1) / m, q);
            bool ok = true;
            for (int p : pf) if (powmod(w, m / p, q) == 1) { ok = false; break; }
            if (ok) { omega = w; break; }
        }
        ModPrime M; M.q = q; M.pw.resize(m);
        M.pw[0] = 1;
        for (int k = 1; k < m; k++) M.pw[k] = mulmod(M.pw[k - 1], omega, q);
        primes.push_back(M);
        bits += log2((double)q);
    }
    fprintf(stderr, "phi(m)=%d, using %zu primes (%.0f bits >= %.0f)\n", phi, primes.size(), bits, needBits);
}
static bool exactInS(const int* s) {
    for (auto& M : primes) {
        u64 a = 0, b = 0;
        for (int i = 0; i < d; i++) {
            a += M.pw[s[i]]; if (a >= M.q) a -= M.q;
            b += M.pw[(m - s[i]) % m]; if (b >= M.q) b -= M.q;
        }
        if (mulmod(a, b, M.q) != (u64)(d - 1) % M.q) return false;
    }
    return true;
}

// ---------- multisets ----------
typedef vector<int> Tup;
static Tup canonTrans(const Tup& s) {  // min over translations of the sorted multiset
    Tup best;
    for (int b = 0; b < d; b++) {
        Tup t(d);
        for (int i = 0; i < d; i++) t[i] = ((s[i] - s[b]) % m + m) % m;
        sort(t.begin(), t.end());
        if (best.empty() || t < best) best = t;
    }
    return best;
}
static vector<int> units;
static Tup canonFull(const Tup& s) {
    Tup best;
    for (int u : units) {
        Tup t(d);
        for (int i = 0; i < d; i++) t[i] = (int)((long long)u * s[i] % m);
        t = canonTrans(t);
        if (best.empty() || t < best) best = t;
    }
    return best;
}

static double cs[4096], sn[4096];
static set<Tup> classes;  // Sym(d) x translation classes in S
static long long nFloatCand = 0, nFloatReject = 0;

static void dfs(int k, int* s, double px, double py) {
    // s[0..k-1] placed
    double target = sqrt((double)(d - 1));
    int left = d - k;
    double r = hypot(px, py);
    if (fabs(r - target) > left + 1e-9) return;
    if (left == 1) {
        // solve |P + e^{i theta}|^2 = d-1 for theta = 2 pi v / m, v >= s[k-1]
        if (r < 1e-12) return;
        double c = ((double)(d - 2) - r * r) / (2 * r);
        if (c > 1 + 1e-9 || c < -1 - 1e-9) return;
        c = max(-1.0, min(1.0, c));
        double ph = atan2(py, px), a = acos(c);
        int cand[6], nc = 0;
        for (int sg = -1; sg <= 1; sg += 2) {
            double th = ph + sg * a;
            double v = th * m / (2 * M_PI);
            long long vr = llround(v);
            for (long long dv = -1; dv <= 1; dv++) {
                int vv = (int)(((vr + dv) % m + m) % m);
                bool dup = false;
                for (int i = 0; i < nc; i++) if (cand[i] == vv) dup = true;
                if (!dup) cand[nc++] = vv;
            }
        }
        for (int i = 0; i < nc; i++) {
            int v = cand[i];
            if (v < s[k - 1]) continue;
            double qx = px + cs[v], qy = py + sn[v];
            if (fabs(qx * qx + qy * qy - (d - 1)) > 1e-6) continue;
            nFloatCand++;
            s[k] = v;
            if (!exactInS(s)) { nFloatReject++; continue; }
            Tup t(s, s + d);
            classes.insert(canonTrans(t));
        }
        return;
    }
    for (int v = s[k - 1]; v < m; v++) {
        s[k] = v;
        dfs(k + 1, s, px + cs[v], py + sn[v]);
    }
}

// ---------- hash set of encoded elements of G (normalized s_0 = 0) ----------
static u64 encode(const int* s) {  // s arbitrary representative
    u64 c = 0;
    for (int i = 1; i < d; i++) c += (u64)(((s[i] - s[0]) % m + m) % m) * mpow[i - 1];
    return c;
}
static u64 EMPTY = ~0ULL;
static vector<u64> table;
static u64 hmask;
static inline u64 mix(u64 x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}
static bool hinsert(u64 k) {
    u64 h = mix(k) & hmask;
    while (table[h] != EMPTY) { if (table[h] == k) return false; h = (h + 1) & hmask; }
    table[h] = k; return true;
}
static inline bool hfind(u64 k) {
    u64 h = mix(k) & hmask;
    while (table[h] != EMPTY) { if (table[h] == k) return true; h = (h + 1) & hmask; }
    return false;
}
static void decode(u64 c, int* s) {
    s[0] = 0;
    for (int i = 1; i < d; i++) { s[i] = c % m; c /= m; }
}

// ---------- clique search ----------
typedef vector<u64> Bits;
static int W;
static vector<Bits> adj;
static vector<vector<int>> found;
static long long maxsol = 1000000;
static void clique(vector<int>& cur, Bits P, int need) {
    if ((long long)found.size() >= maxsol) return;
    int cnt = 0;
    for (u64 w : P) cnt += __builtin_popcountll(w);
    if ((int)cur.size() + cnt < need) return;
    if ((int)cur.size() == need) { found.push_back(cur); return; }
    for (int i = 0; i < W * 64; i++) {
        if (!(P[i >> 6] >> (i & 63) & 1)) continue;
        P[i >> 6] &= ~(1ULL << (i & 63));
        Bits Q(W);
        for (int j = 0; j < W; j++) Q[j] = P[j] & adj[i][j];
        cur.push_back(i);
        clique(cur, Q, need);
        cur.pop_back();
        cnt--;
        if ((int)cur.size() + cnt < need) return;
    }
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s d m [maxsol]\n", argv[0]); return 1; }
    d = atoi(argv[1]); m = atoi(argv[2]); N = d * d - d + 1;
    if (argc > 3) maxsol = atoll(argv[3]);
    mpow.assign(d, 1);
    for (int i = 1; i < d; i++) mpow[i] = mpow[i - 1] * m;
    for (int k = 1; k < m; k++) if (std::gcd(k, m) == 1) units.push_back(k);
    if (m == 1) units.push_back(1);
    for (int k = 0; k < m; k++) { cs[k] = cos(2 * M_PI * k / m); sn[k] = sin(2 * M_PI * k / m); }
    setupPrimes();
    auto t0 = chrono::steady_clock::now();

    int s[64]; s[0] = 0;
    if (d >= 2) dfs(1, s, 1.0, 0.0);

    // expand S
    vector<u64> elems;
    for (auto& M : classes) {
        Tup t = M;  // sorted
        do { elems.push_back(encode(t.data())); } while (next_permutation(t.begin(), t.end()));
    }
    size_t cap = 1; while (cap < 2 * elems.size() + 16) cap <<= 1;
    table.assign(cap, EMPTY); hmask = cap - 1;
    vector<u64> S;
    for (u64 e : elems) if (hinsert(e)) S.push_back(e);
    elems.clear(); elems.shrink_to_fit();

    if (getenv("DUMP_CLASSES")) {  // optional: write the Sym(d) x translation classes of S
        FILE* f = fopen(getenv("DUMP_CLASSES"), "w");
        for (auto& M : classes) { for (int a = 0; a < d; a++) fprintf(f, "%d%c", M[a], a + 1 < d ? ' ' : '\n'); }
        fclose(f);
        if (getenv("DUMP_ONLY")) return 0;
    }
    // orbit representatives under Sym(d) x units
    set<Tup> reps;
    for (auto& M : classes) reps.insert(canonFull(M));
    printf("d=%d m=%d N=%d |S|=%zu classes=%zu orbits=%zu (float candidates %lld, rejected exactly %lld)\n",
           d, m, N, S.size(), classes.size(), reps.size(), nFloatCand, nFloatReject);
    fflush(stdout);

    long long totalSol = 0, groupSol = 0;
    int ri = 0, maxDegAll = 0;
    vector<int> Sx(S.size() * 0);
    for (auto& R : reps) {
        const Tup& r = R;
        // V(r)
        vector<u64> V;
        int x[64], y[64];
        u64 rc = encode(r.data());
        for (u64 e : S) {
            if (e == rc) continue;
            decode(e, x);
            for (int i = 0; i < d; i++) y[i] = (x[i] - r[i] + m) % m;
            if (hfind(encode(y))) V.push_back(e);
        }
        int n = V.size();
        vector<vector<int>> nb(n);
        vector<vector<int>> vs(n, vector<int>(d));
        for (int i = 0; i < n; i++) decode(V[i], vs[i].data());
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                for (int a = 0; a < d; a++) y[a] = (vs[i][a] - vs[j][a] + m) % m;
                if (hfind(encode(y))) { nb[i].push_back(j); nb[j].push_back(i); }
            }
        int maxDeg = 0;
        for (int i = 0; i < n; i++) maxDeg = max(maxDeg, (int)nb[i].size());
        maxDegAll = max(maxDegAll, maxDeg);
        // (N-3)-core
        vector<int> deg(n), alive(n, 1);
        for (int i = 0; i < n; i++) deg[i] = nb[i].size();
        deque<int> qu;
        for (int i = 0; i < n; i++) if (deg[i] < N - 3) { alive[i] = 0; qu.push_back(i); }
        while (!qu.empty()) {
            int v = qu.front(); qu.pop_front();
            for (int w : nb[v]) if (alive[w] && --deg[w] < N - 3) { alive[w] = 0; qu.push_back(w); }
        }
        vector<int> core;
        for (int i = 0; i < n; i++) if (alive[i]) core.push_back(i);
        long long solsHere = 0, groupsHere = 0;
        if (!core.empty()) {
            int c = core.size();
            W = (c + 63) / 64;
            adj.assign(c, Bits(W, 0));
            vector<int> pos(n, -1);
            for (int i = 0; i < c; i++) pos[core[i]] = i;
            for (int i = 0; i < c; i++)
                for (int w : nb[core[i]]) if (pos[w] >= 0) adj[i][pos[w] >> 6] |= 1ULL << (pos[w] & 63);
            Bits P(W, 0);
            for (int i = 0; i < c; i++) P[i >> 6] |= 1ULL << (i & 63);
            found.clear();
            vector<int> cur;
            clique(cur, P, N - 2);
            for (auto& cl : found) {
                // X = {0, r} u clique ; test closure under addition in G
                vector<vector<int>> X;
                X.push_back(vector<int>(d, 0));
                X.push_back(r);
                for (int i : cl) X.push_back(vs[core[i]]);
                unordered_set<u64> Xs;
                for (auto& v : X) Xs.insert(encode(v.data()));
                bool grp = true;
                for (auto& u : X) { for (auto& v : X) {
                    for (int a = 0; a < d; a++) y[a] = (u[a] + v[a]) % m;
                    if (!Xs.count(encode(y))) { grp = false; break; } } if (!grp) break; }
                solsHere++; if (grp) groupsHere++;
            }
        }
        totalSol += solsHere; groupSol += groupsHere;
        printf("orbit %d rep=(", ri);
        for (int a = 0; a < d; a++) printf("%d%s", r[a], a + 1 < d ? "," : "");
        printf(") |V|=%d maxdeg=%d core=%zu solutions=%lld groups=%lld\n", n, maxDeg, core.size(), solsHere, groupsHere);
        fflush(stdout);
        ri++;
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("RESULT d=%d m=%d |S|=%zu orbits=%zu maxdeg=%d solutions=%lld groups=%lld nongroup=%lld time=%.1fs\n",
           d, m, S.size(), reps.size(), maxDegAll, totalSol, groupSol, totalSol - groupSol, sec);
    return 0;
}
