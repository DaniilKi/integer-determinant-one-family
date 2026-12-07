"""d=62: profile of (L,M)=(7704a,8980) over F_14957[a]/(a^2+3639), and the (P,Q,r) it corresponds to
under k=c (paper convention) versus k=c*b^(d-4) (research-record convention). Also sanity of brute-force counts."""
import flint, sys
p=14957; d=62; b=61; c=60
Rm=flint.fmpz_mod_poly_ctx(p); ctx=flint.fq_default_ctx(p,2,'a',modulus=Rm([3639,0,1])); a=ctx.gen()
PC=flint.fq_default_poly_ctx(ctx)
L=7704*a; M=ctx(8980)
f=PC([M,-L,ctx(-1)]+[ctx(0)]*(d-3)+[ctx(1)])
_,facs=f.factor()
degs=sorted((g.degree(),e) for g,e in facs)
dbl=sorted(str(-g.coeffs()[0]) for g,e in facs if e==2)
print('(L,M)=(7704a,8980): factors', degs, 'double roots', dbl, 'expected a and', 10115*a)
ok1 = degs==[(1,2),(1,2),(19,1),(39,1)] and set(dbl)=={str(a),str(10115*a)}
for name,k in [('k=c',c),('k=c*b^(d-4)',c*pow(b,d-4))]:
    g=pow(c*k,-1,p)   # gamma
    P=(g*8980*pow(b,-1,p))%p; Qc=(g*7704)%p
    print(name,': (P,Q,r) = (%d, %d a, 1)'%(P,Qc))
print('PASS' if ok1 else 'FAIL'); sys.exit(0 if ok1 else 1)
