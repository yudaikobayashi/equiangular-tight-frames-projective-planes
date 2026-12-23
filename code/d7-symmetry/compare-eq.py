"""Compare two equation files as sets of equations (terms as linear forms, up to conjugating a whole equation)."""
import sys
def parse(fn):
    tok = open(fn).read().split(); p = 0
    def nx():
        nonlocal p; p += 1; return int(tok[p-1])
    nv, ne, D = nx(), nx(), nx(); eqs = set()
    for _ in range(ne):
        terms = []
        for _ in range(nx()):
            L = {}
            for _ in range(nx()):
                k = nx(); c = nx(); L[k] = L.get(k, 0) + c
            terms.append(tuple(sorted((k, c) for k, c in L.items() if c)))
        t1 = tuple(sorted(terms)); t2 = tuple(sorted(tuple((k, -c) for k, c in t) for t in terms))
        eqs.add(min(t1, t2))
    return nv, D, eqs
a, b = parse(sys.argv[1]), parse(sys.argv[2])
print(sys.argv[1], "vs", sys.argv[2], ": nv", a[0], b[0], "D", a[1], b[1], "eqs", len(a[2]), len(b[2]),
      "only first", len(a[2]-b[2]), "only second", len(b[2]-a[2]))
