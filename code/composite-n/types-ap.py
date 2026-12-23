from common import *
from fractions import Fraction
import sys

pairs = [(24, 7), (33, 7), (57, 31), (73, 7), (84, 19), (12, 19), (37, 43), (45, 283), (93, 199), (49, 181)]
for d, p in pairs:
    R = enum_types(d, p)
    n, N, m = R['n'], R['N'], R['m']
    need = (d - 2) * (m - 1)
    print(f"== (d,p)=({d},{p}) N={N} m={m} n={n} T={R['T'] if R['w']<20 else '|T|='+str(R['w'])} w={R['w']} orbits={len(R['orbs'])} "
          f"candidates(2 eqns)={R['cand']} types={len(R['types'])} need (d-2)(m-1)={need}")
    if R['w'] < 20: print("   orbits:", R['orbs'])
    As = {}
    for k0, kv, E in R['types']:
        a1 = A_formula(E, p)
        a2 = A_brute(E, p) if d <= 60 else None
        if a2 is not None: assert a1 == a2, (a1, a2)
        As.setdefault(k0, set()).add(a1)
        print(f"   k0={k0} k={kv} A={a1}" + ("" if a2 is not None else " (formula only)"))
    sys.stdout.flush()
    # AP consequence
    if As:
        allA = set().union(*As.values())
        if len(allA) == 1:
            A0 = allA.pop()
            print(f"   all A equal {A0}; need {need}: {'CONTRADICTION' if A0 != need else 'ok'}")
        else:
            print("   A by k0:", {k: sorted(v) for k, v in As.items()})
