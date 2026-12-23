# re-run Groebner for the disconnected leaves with lex order; also numeric scan of free parameter
import sympy as sp, solve, cmath, math
orig = solve.groebner_check
def gc(ms,p,P,info,comps):
    print(ms,"components",len(comps))
    # numeric: scan free offsets on a fine grid, report min residual
    import itertools
    best=1e9
    N=720
    r=len(comps)-1
    for ts in itertools.product(range(N),repeat=r):
        t={comps[0]:0}; 
        for j,c in enumerate(comps[1:]): t[c]=ts[j]/N
        x=[float(t[info[i][0]]+info[i][1]) for i in range(7)]
        res=max(abs(sum(cmath.exp(2j*math.pi*(x[a]-x[b])) for a,b in P.get(c,[]))-(0 if c==0 else 1)) for c in range(p))
        best=min(best,res)
    print("  min residual on grid",best)
    s_old = orig(ms,p,P,info,comps)
    import sympy
    sympy_groebner=sp.groebner
    def lexg(*a,**k):
        k["order"]="lex"; return sympy_groebner(*a,**k)
    sp.groebner=lexg
    s_new=orig(ms,p,P,info,comps)
    sp.groebner=sympy_groebner
    print("  grevlex:",s_old,"lex:",s_new)
    return s_new
solve.groebner_check=gc
for ms in [[0,0,1,2,5,16,18],[0,1,2,3,5,14,17]]:
    solve.solve_config(ms,23)
