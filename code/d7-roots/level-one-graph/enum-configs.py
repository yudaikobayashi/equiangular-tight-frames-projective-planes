# Enumerate 7-point multisets in Z_p whose differences cover Z_p^*,
# up to affine maps i -> u*i + t (u in Z_p^*) and reordering.
# Independent re-implementation (does not use d7_unital/*).
import sys, itertools, json

def canon(ms, p):
    best = None
    for u in range(1, p):
        im = [(u * m) % p for m in ms]
        for t in set(im):
            cand = tuple(sorted((v - t) % p for v in im))
            if best is None or cand < best:
                best = cand
    return best

def covers(ms, p):
    s = set()
    for a in ms:
        for b in ms:
            if a != b:
                s.add((a - b) % p)
    return len(s) == p - 1

def enum(p, d=7):
    found = set()
    # distinct support size k; at least two distinct points, normalise to contain 0,1
    for k in range(2, d + 1):
        if k * (k - 1) < p - 1:
            continue
        for rest in itertools.combinations(range(2, p), k - 2):
            supp = (0, 1) + rest
            if not covers(supp, p):
                continue
            # multiplicities: distribute d-k extra copies over support
            for extra in itertools.combinations_with_replacement(supp, d - k):
                ms = list(supp) + list(extra)
                found.add(canon(ms, p))
    return sorted(found)

if __name__ == "__main__":
    out = {}
    for p in [int(a) for a in sys.argv[1:]]:
        cs = enum(p)
        out[p] = cs
        print(p, len(cs), flush=True)
        with open(f"configs_p{p}.json", "w") as f:
            json.dump(cs, f)
