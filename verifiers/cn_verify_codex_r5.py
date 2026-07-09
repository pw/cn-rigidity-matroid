#!/usr/bin/env python3
"""Verify Codex xhigh's round-5 claim our side.

Claim: gadget G(x,z) on free a,b,c with edges
  loop(a,2), a->b:0, a->b:x, a->c:0, a->c:2, b->c:z   (x,z ODD)
has rho_4 (6x6) determinant proportional to cos((x+z)*pi/8), hence
  FLEXIBLE (rank 5) iff x+z == 4 (mod 8), else RIGID (rank 6);
and that condition == the triangle a->b(x),b->c(z),c->a(0) having gain x+z,
i.e. subgroup ORDER 2 -- a profile-visible subgraph (so NO strong pair from
this family; the affine-transfer fingerprint is NOT count-invisible).
"""
import sys, math, cmath
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
import sympy as sp
from cn_orbit_lab import orbit_matrix
from cn_strong_collision import num_rank
from cn_gain_sparsity import passes_thm76, zkj_matroid_rank, gain_order

K = 8
def gadget(x, z):
    return [('a','a',2), ('a','b',0), ('a','b',x), ('a','c',0), ('a','c',2), ('b','c',z)]
free = ['a','b','c']

print("="*72); print("(1) rho_4 rank sweep over ODD (x,z), vs prediction x+z==4 mod 8 -> flex"); print("="*72)
print(f"  {'x':>2} {'z':>2} {'x+z%8':>5} {'predict':>8} | {'A_4(fast)':>9} {'A_4(exact)':>10} {'verdict':>8}  {'MATCH':>5}")
allok = True
for x in (1,3,5,7):
    for z in (1,3,5,7):
        E = gadget(x,z)
        s = (x+z) % 8
        predict_flex = (s == 4)
        A_fast = num_rank(E, free, 4)
        # exact symbolic rank (6x6, roots of unity exact)
        p = {v: sp.Matrix(list(sp.symbols(f"x_{v} y_{v}", real=True))) for v in free}
        M = orbit_matrix(K, E, free, p, 4)
        A_exact = sp.simplify(M).rank()
        flex = (A_exact < 6)
        match = (flex == predict_flex) and (A_fast == A_exact)
        allok &= match
        print(f"  {x:>2} {z:>2} {s:>5} {'FLEX' if predict_flex else 'rigid':>8} | "
              f"{A_fast:>9} {A_exact:>10} {'FLEX' if flex else 'rigid':>8}  {'ok' if match else 'XX':>5}")
print(f"  -> rank claim holds for all 16 odd pairs: {allok}")

print("\n"+"="*72); print("(2) determinant zero-set: det(O_4) numeric vs cos((x+z)pi/8)"); print("="*72)
def _rot(g): th=2*math.pi*g/K; import numpy as np; return np.array([[math.cos(th),-math.sin(th)],[math.sin(th),math.cos(th)]])
import numpy as np
def _rho4(g): return (-1)**g
def Onum(E, P):
    col={v:2*i for i,v in enumerate(free)}; rows=[]
    for (u,v,g) in E:
        row=np.zeros(6,dtype=complex)
        if u!=v:
            bu=P[u]-_rot(g)@P[v]; bv=_rho4(g)*(P[v]-_rot(-g)@P[u])
            row[col[u]:col[u]+2]=bu; row[col[v]:col[v]+2]=bv
        else:
            row[col[u]:col[u]+2]=P[u]+_rho4(g)*P[u]-_rot(g)@P[u]-_rho4(g)*(_rot(-g)@P[u])
        rows.append(row)
    return np.array(rows)
rng=np.random.default_rng(11); P={v:rng.standard_normal(2) for v in free}
print(f"  {'x':>2} {'z':>2} | {'|det O_4|':>12} {'|cos((x+z)pi/8)|':>16} {'both~0?':>8}")
for x in (1,3,5,7):
    for z in (1,3,5,7):
        d=abs(np.linalg.det(Onum(gadget(x,z),P)))
        c=abs(math.cos((x+z)*math.pi/8))
        agree = (d<1e-9) == (c<1e-12)
        print(f"  {x:>2} {z:>2} | {d:>12.3e} {c:>16.3e} {'YES' if agree else 'NO!':>8}")

print("\n"+"="*72); print("(3) the fingerprint is PROFILE-VISIBLE: triangle gain + count verdict"); print("="*72)
for (x,z,tag) in [(1,3,'flex x+z=4'),(1,1,'rigid x+z=2'),(5,7,'flex x+z=12~4'),(1,7,'rigid x+z=8~0')]:
    E=gadget(x,z)
    tri=[('a','b',x),('b','c',z),('a','c',0)]      # triangle subgraph (c->a is reverse of a->c:0)
    tord=gain_order(tri,set(),K)
    p76=passes_thm76(E,set(),K); P4=zkj_matroid_rank(E,set(),K,4); A4=num_rank(E,free,4)
    print(f"  ({x},{z}) {tag:14}: triangle <gain {(x+z)%8}> ORDER {tord} | "
          f"A_4={A4} P_4={P4} passes76={p76}  -> {'COUNTEREX' if (p76 and A4<P4) else 'count-correct'}")
print("\n  => flex<->rigid in this family is distinguished by the triangle's subgroup ORDER")
print("     (2 vs not-2) -- a SUBGRAPH PROFILE. So the count is NOT blind here: no weak OR")
print("     strong indistinguishable pair from the affine-transfer family. (Contrast F,R:")
print("     single-loop parity collapse where <1,3>=<1,2>=Z_8 IS count-invisible.)")
print(f"\nRESULT: rank claim verified = {allok}")
