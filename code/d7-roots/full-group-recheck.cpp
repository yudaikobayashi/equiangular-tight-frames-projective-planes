// Independent recheck: S = { s in Z_m^d / diag : |sum zeta^{s_a}|^2 = T },
// then for each orbit rep s (S_d x Galois), V(s) and its K-core.
// usage: recheck d m T K [rep0 rep1 ... rep_{d-1}]   (optional: only test the orbit of this s)
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int d, m, T, K;
vector<ll> powm;
vector<ll> Phi; // cyclotomic polynomial coefficients, low degree first

vector<ll> polydiv(vector<ll> a, const vector<ll>& b) { // exact division a/b, b monic
    int n = a.size() - 1, k = b.size() - 1;
    vector<ll> q(max(0, n - k + 1), 0);
    for (int i = n; i >= k; i--) {
        ll c = a[i]; q[i - k] = c;
        if (c) for (int j = 0; j <= k; j++) a[i - k + j] -= c * b[j];
    }
    for (int i = 0; i < k; i++) if (a[i] != 0) { fprintf(stderr, "division not exact\n"); exit(1); }
    return q;
}
vector<ll> cyclo(int n) {
    vector<ll> a(n + 1, 0); a[0] = -1; a[n] = 1;
    for (int e = 1; e < n; e++) if (n % e == 0) a = polydiv(a, cyclo(e));
    return a;
}
// exact test: sum_{a!=b} zeta^{s_a-s_b} == T-d  <=>  poly (sum x^{..}) - (T-d) divisible by Phi_m
bool exactTest(const int* s) {
    vector<ll> c(m, 0);
    c[0] -= (T - d);
    for (int a = 0; a < d; a++) for (int b = 0; b < d; b++) if (a != b) c[((s[a] - s[b]) % m + m) % m]++;
    int k = Phi.size() - 1;
    for (int i = m - 1; i >= k; i--) {
        ll v = c[i]; if (!v) continue;
        for (int j = 0; j <= k; j++) c[i - k + j] -= v * Phi[j];
    }
    for (int i = 0; i < k; i++) if (c[i]) return false;
    return true;
}
ll enc(const int* s) { // normalize s_0 = 0
    ll code = 0;
    for (int a = 1; a < d; a++) code = code * m + (((s[a] - s[0]) % m + m) % m);
    return code;
}
void dec(ll code, int* s) {
    s[0] = 0;
    for (int a = d - 1; a >= 1; a--) { s[a] = code % m; code /= m; }
}
vector<int> units;
ll canon(const int* s) {
    ll best = LLONG_MAX; int v[16];
    for (int k : units) for (int c = 0; c < m; c++) {
        for (int a = 0; a < d; a++) v[a] = (int)(((ll)k * s[a] + c) % m);
        sort(v, v + d);
        ll code = 0; for (int a = 0; a < d; a++) code = code * m + v[a];
        if (code < best) best = code;
    }
    return best;
}
int main(int argc, char** argv) {
    d = atoi(argv[1]); m = atoi(argv[2]); T = atoi(argv[3]); K = atoi(argv[4]);
    Phi = cyclo(m);
    for (int k = 1; k < m; k++) if (__gcd(k, m) == 1) units.push_back(k);
    ll M = 1; for (int a = 1; a < d; a++) M *= m;
    vector<double> cs(m), sn(m);
    for (int j = 0; j < m; j++) { cs[j] = cos(2 * M_PI * j / m); sn[j] = sin(2 * M_PI * j / m); }
    vector<char> inS(M, 0);
    vector<ll> Slist;
    ll floatCand = 0, nearMiss = 0;
    int s[16];
    for (ll code = 0; code < M; code++) {
        dec(code, s);
        double re = 0, im = 0;
        for (int a = 0; a < d; a++) { re += cs[s[a]]; im += sn[s[a]]; }
        double v = re * re + im * im;
        if (fabs(v - T) < 1e-3) {
            floatCand++;
            if (exactTest(s)) { inS[code] = 1; Slist.push_back(code); }
            else nearMiss++;
        }
    }
    printf("d=%d m=%d T=%d K=%d  float-candidates=%lld exact |S|=%zu (float cand. failing exact: %lld)\n",
           d, m, T, K, floatCand, Slist.size(), nearMiss);
    // sanity: S closed under negation / units / perms -> check negation & units
    {
        ll bad = 0; int t[16];
        for (ll c : Slist) { dec(c, s); for (int k : units) { for (int a = 0; a < d; a++) t[a] = (k * s[a]) % m; if (!inS[enc(t)]) bad++; } }
        printf("Galois-closure violations: %lld\n", bad);
    }
    // orbits
    map<ll, pair<ll, ll>> orb; // canon -> (rep code, size)
    for (ll c : Slist) { dec(c, s); ll cc = canon(s); auto it = orb.find(cc); if (it == orb.end()) orb[cc] = {c, 1}; else it->second.second++; }
    printf("orbits: %zu\n", orb.size());
    ll filterCanon = -1;
    if (argc > 5) { int r[16]; for (int a = 0; a < d; a++) r[a] = atoi(argv[5 + a]); filterCanon = canon(r);
        printf("filter rep in S? %d\n", (int)inS[enc(r)]); }
    int nonempty = 0;
    for (auto& kv : orb) {
        if (filterCanon >= 0 && kv.first != filterCanon) continue;
        int sv[16], t[16], w[16];
        dec(kv.second.first, sv);
        vector<ll> V;
        for (ll c : Slist) {
            if (c == kv.second.first) continue;
            dec(c, t);
            for (int a = 0; a < d; a++) w[a] = t[a] - sv[a];
            if (inS[enc(w)]) V.push_back(c);
        }
        int n = V.size();
        vector<vector<int>> T2(n, vector<int>(d));
        for (int i = 0; i < n; i++) { dec(V[i], t); for (int a = 0; a < d; a++) T2[i][a] = t[a]; }
        vector<vector<int>> adj(n);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            for (int a = 0; a < d; a++) w[a] = T2[i][a] - T2[j][a];
            if (inS[enc(w)]) { adj[i].push_back(j); adj[j].push_back(i); }
        }
        vector<int> deg(n); vector<char> alive(n, 1);
        int maxdeg = 0; ll edges = 0;
        for (int i = 0; i < n; i++) { deg[i] = adj[i].size(); maxdeg = max(maxdeg, deg[i]); edges += deg[i]; }
        deque<int> q; for (int i = 0; i < n; i++) if (deg[i] < K) { alive[i] = 0; q.push_back(i); }
        while (!q.empty()) { int u = q.front(); q.pop_front(); for (int v : adj[u]) if (alive[v] && --deg[v] < K) { alive[v] = 0; q.push_back(v); } }
        int core = 0; for (int i = 0; i < n; i++) core += alive[i];
        if (core) nonempty++;
        printf("rep (");
        for (int a = 0; a < d; a++) printf("%d%s", sv[a], a + 1 < d ? "," : "");
        printf(") orbit=%lld |V|=%d edges=%lld maxdeg=%d %d-core=%d\n", kv.second.second, n, edges / 2, maxdeg, K, core);
        fflush(stdout);
    }
    printf("orbits with nonempty core: %d\n", nonempty);
}
