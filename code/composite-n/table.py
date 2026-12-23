from common import factor, order
pairs = []; surv = []
for d in range(3, 101):
    n = d - 1; N = d*d - d + 1; fN = factor(N)
    if len(fN) == 1 and list(fN.values())[0] == 1: continue      # N prime
    if len(fN) == 1:
        print("prime power N:", d, N, fN); continue                 # d=19
    for p in sorted(fN):
        if p <= 3: continue
        pairs.append((d, p))
        reasons = []
        for l, e in factor(n).items():
            if e % 2 == 1 and order(l, p) % 2 == 0: reasons.append(f"p:two l={l}")
        for l, e in fN.items():
            if l != p and e % 2 == 1 and order(l, p) % 2 == 0: reasons.append(f"dL l={l}")
        r = 1
        while p**(r-1) < N: r += 1
        if r > (d-1)//2: reasons.append(f"r_min={r}>{(d-1)//2}")
        sc = [l for l in factor(n) if order(l, p) % 2 == 0]   # Theorem t:sc (any exponent)
        tag = "EXCL" if reasons else "SURV"
        if not reasons: surv.append((d, p))
        if d <= 23 or not reasons:
            print(f"{tag} d={d} N={N}={fN} p={p} m={N//p} {reasons} t:sc={sc}")
print("pairs:", len(pairs))
print("survivors:", surv)
