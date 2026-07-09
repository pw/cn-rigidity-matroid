#!/usr/bin/env python3
"""Hammer the load-bearing lemmas of Pro's round-7 proof (A_{k/2} = R_{k/2}).

(1) DEVELOPMENT IDENTITY (sec 2): the parity-block orbit row equals a developed ordinary
    rigidity row on the copy-identification subspace.
(2) ROTATION-BLOCK FACT (sec 3): tau(g)=(-1)^g R^g has NO rank-one fixed line (dim Fix in {0,2}).
(3) CORE-FREE LEMMA (sec 5, the crux): every LP-S-independent, split-rigid-core-FREE edge set is
    orbit-independent. Directly falsifiable -> census n=2 (k=8); n=3 launched separately.
"""
import sys, itertools
sys.path.insert(0,'/home/exedev/MathDyad/rigidity')
import sympy as sp
from cn_orbit_lab import rot
from cn_gain_sparsity import is_Zkj_gain_sparse
from cn_enumerate import num_rank, edge_menu
from cn_gain_sparsity import _verts_of
from cn_signed_split import _split_rigid_cores
K=8

print("="*72); print("(1) development identity (sec 2), symbolic, several (h,g)"); print("="*72)
pu=sp.Matrix(sp.symbols('pux puy',real=True)); pv=sp.Matrix(sp.symbols('pvx pvy',real=True))
uu=sp.Matrix(sp.symbols('uux uuy',real=True)); uv=sp.Matrix(sp.symbols('uvx uvy',real=True))
def Rm(h): return rot(h,K)
ok1=True
for h in range(0,4):
    for g in range(0,5):
        ptil_u=Rm(h)*pu; ptil_v=Rm(h+g)*pv
        util_u=(-1)**h*Rm(h)*uu; util_v=(-1)**(h+g)*Rm(h+g)*uv
        LHS=((ptil_u-ptil_v).T*(util_u-util_v))[0]
        RHS=((-1)**h*((pu-Rm(g)*pv).T*(uu-(-1)**g*Rm(g)*uv))[0])
        if sp.simplify(LHS-RHS)!=0: ok1=False; print(f"   MISMATCH h={h} g={g}")
print(f"  identity holds for all tested (h,g): {ok1}")

print("\n"+"="*72); print("(2) tau(g)=(-1)^g R^g has no rank-one fixed line (dim Fix in {0,2})"); print("="*72)
ok2=True
for g in range(K):
    T=(-1)**g*Rm(g)
    # fixed space = ker(T - I); rank-one fixed line would be dim 1
    d=2-(T-sp.eye(2)).rank()
    if d==1: ok2=False
    tag = "I (LP-S kernel, dim2)" if sp.simplify(T-sp.eye(2))==sp.zeros(2) else ("rotation, dim0" if d==0 else f"DIM {d}!")
    print(f"  g={g}: tau=(-1)^{g}R^{g}, dim Fix={d}  {tag}")
print(f"  dim Fix(tau) in {{0,2}} for all g (no rank-one rotation line): {ok2}")

print("\n"+"="*72); print("(3) CORE-FREE LEMMA census, n=2, k=8 (the completeness crux)"); print("="*72)
free=['a','b']; menu=edge_menu(free)
checked=0; viol=0; bad=[]
for r in range(1, 2*len(free)+1):                  # LP-S independent => |F| <= 2|V|
    for idx in itertools.combinations(range(len(menu)), r):
        F=[menu[i] for i in idx]
        if not is_Zkj_gain_sparse(F,set(),K,4): continue     # LP-S (Z_8^4) independent
        if _split_rigid_cores(F,K): continue                 # core-FREE only
        checked+=1
        verts=sorted(_verts_of(F))
        if num_rank(F,verts,4)!=len(F):                      # must be orbit-INDEPENDENT
            viol+=1
            if len(bad)<4: bad.append(F)
print(f"  LP-S-independent core-free sets checked: {checked}")
print(f"  orbit-DEPENDENT violations (core-free lemma fails if >0): {viol}")
for F in bad: print(f"    VIOLATION: {F}")
print(f"\n  CORE-FREE LEMMA holds at n=2: {viol==0}")
print("="*72)
print(f"PROOF LEMMAS CORROBORATED (n=2): dev-identity={ok1}  rotation-fact={ok2}  core-free={viol==0}")
