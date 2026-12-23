# Delsarte identity on random sets (identity holds for any X): direct vs |C| + sum_{x!=x'} K/N
from delsarte33 import kc_counts, num_value
import itertools, cmath, random
random.seed(1)
p, d = 7, 5
def bar(x):
    s = sum(x) * pow(d, -1, p) % p
    return [(a - s) % p for a in x]
for trial in range(3):
    X = [tuple(random.randrange(p) for _ in range(d)) for _ in range(9)]
    for pattern in [(1,), (2, 4, 6), (3, 4, 4, 6), (1, 4)]:
        C = set()
        for pos in itertools.permutations(range(d), len(pattern)):
            y = [0]*d
            for i, q in enumerate(pattern): y[pos[i]] = q
            C.add(tuple(y))
        direct = sum(abs(sum(cmath.exp(2j*cmath.pi*sum(a*b for a, b in zip(y, bar(x)))/p) for x in X))**2 for y in C)/len(X)
        f = len(C) + sum(num_value(kc_counts(bar([(a-b) % p for a, b in zip(x2, x)]), p, list(pattern)), p).real
                         for x in X for x2 in X if x != x2)/len(X)
        print(trial, pattern, len(C), round(direct, 9), round(f, 9))
