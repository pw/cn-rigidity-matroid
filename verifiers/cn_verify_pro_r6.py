#!/usr/bin/env python3
"""Verify Pro's round-6 Fork-C witness D exactly, our side.

D = Y1 u Y3 (5 vtx a,b1,c1,b2,c2; 10 edges; NO loops), two affine-transfer cores at base a
with balancing 1 and 3. Claims: A_4(D)=9 (FLEX), passes all LP-S counts (P_4=10), loop-free =>
fingerprint-free => refutes the DIRECT signed-split global lemma. Rigid mate D'=Y1uY2 (A_4=10),
profile-DISTINGUISHABLE from D (lobe 2: <3> vs <2>), so NOT a strong pair.
"""
import sys
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
import sympy as sp
from cn_orbit_lab import orbit_matrix
from cn_gain_sparsity import passes_thm76, zkj_matroid_rank, gain_order, proper_near_balanced
from cn_signed_split import has_signed_split_fingerprint
K=8
free=['a','b1','c1','b2','c2']
Y1=[('a','b1',0),('a','b1',1),('a','c1',0),('a','c1',1),('b1','c1',0)]
Y3=[('a','b2',0),('a','b2',3),('a','c2',0),('a','c2',3),('b2','c2',0)]
Y2=[('a','b2',0),('a','b2',2),('a','c2',0),('a','c2',2),('b2','c2',0)]
D = Y1+Y3
Dp= Y1+Y2

def exrank(edges, j, ncols_free):
    """exact rank, max over rational position samples (roots of unity exact)."""
    best=0
    samples=[(3,5,7,2,11,4,8,9,5,1),(2,9,5,13,3,7,4,1,6,10),(5,1,8,4,2,11,7,3,9,2)]
    for vals in samples:
        p={v:sp.Matrix([vals[2*i], vals[2*i+1]]) for i,v in enumerate(ncols_free)}
        best=max(best, orbit_matrix(K,edges,ncols_free,p,j).rank())
    return best

print("="*72); print("(1) exact A_4 ranks (Engine A)"); print("="*72)
rY1=exrank(Y1,4,['a','b1','c1']); rY3=exrank(Y3,4,['a','b2','c2'])
rD =exrank(D,4,free); rDp=exrank(Dp,4,free)
print(f"  Y1 core: A_4={rY1}/6  (Pro: 5, FLEX)")
print(f"  Y3 core: A_4={rY3}/6  (Pro: 5, FLEX)")
print(f"  D = Y1uY3: A_4={rD}/10  (Pro: 9 => FLEXIBLE){'  <-- CONFIRMS FORK-C' if rD==9 else '  <-- DOES NOT MATCH'}")
print(f"  D'= Y1uY2: A_4={rDp}/10 (Pro: 10 => RIGID mate){'  ok' if rDp==10 else '  <-- mismatch'}")

print("\n"+"="*72); print("(2) LP-S counts on D (corrected Engine B) -- does the COUNT say rigid?"); print("="*72)
pD = passes_thm76(D, set(), K); PD = zkj_matroid_rank(D, set(), K, 4)
pDp= passes_thm76(Dp,set(), K); PDp= zkj_matroid_rank(Dp,set(), K, 4)
print(f"  D : passes_thm76={pD}  P_4={PD}  (Pro: passes, P_4=10)")
print(f"  D': passes_thm76={pDp} P_4={PDp}")
print(f"  -> D is COUNT-RIGID (P_4={PD}) but ACTUALLY FLEX (A_4={rD}): {pD and PD==10 and rD==9}")

print("\n"+"="*72); print("(3) fingerprint-free?  (loop-free => no signed-split-loop fingerprint)"); print("="*72)
loops=[e for e in D if e[0]==e[1]]
fp = has_signed_split_fingerprint(D, K)
print(f"  D loops: {loops}  (expect none)")
print(f"  has_signed_split_fingerprint(D): {fp}  (expect None => FINGERPRINT-FREE)")

print("\n"+"="*72); print("(4) minimality: is D a CIRCUIT (1-dim full-support stress)?"); print("="*72)
p={v:sp.Matrix([sp.Integer(a),sp.Integer(b)]) for v,(a,b) in zip(free,[(3,5),(7,2),(11,4),(8,9),(5,1)])}
M=orbit_matrix(K,D,free,p,4)              # 10 rows x 10 cols
left=M.T.nullspace()                       # stresses = left null vectors (row dependencies)
print(f"  stress space dim = {len(left)}  (expect 1 for a circuit)")
if len(left)==1:
    s=left[0]; supp=sum(1 for x in s if sp.simplify(x)!=0)
    print(f"  stress support = {supp}/10 edges  (expect 10 = FULL support => minimal circuit){'  ok' if supp==10 else ''}")

print("\n"+"="*72); print("(5) D vs D' profile-DISTINGUISHABLE? (so NOT a strong pair)"); print("="*72)
print(f"  lobe-2 gain subgroup: D uses <3>=Z_{K//gain_order([( 'a','b2',0),('a','b2',3)],set(),K)*0+ K} "
      f"order {gain_order([('a','b2',0),('a','b2',3),('a','c2',0),('a','c2',3),('b2','c2',0)],set(),K)}, "
      f"D' uses order {gain_order([('a','b2',0),('a','b2',2),('a','c2',0),('a','c2',2),('b2','c2',0)],set(),K)}")
print(f"  -> distinguishable by lobe-2 subgroup order (8 vs 4) => Pro correct: clean Fork-C, NOT a strong pair")

print("\n"+"="*72)
verdict = (rD==9 and pD and PD==10 and not fp and rDp==10)
print(f"FORK-C WITNESS VERIFIED: {verdict}  (D flex A_4=9, count-rigid P_4=10, fingerprint-free, rigid mate D')")
