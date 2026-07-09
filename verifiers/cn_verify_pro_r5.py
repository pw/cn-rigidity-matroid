#!/usr/bin/env python3
"""Verify Pro's round-5 affine-transfer theorem, exhaustively, our side.

Family (k even): free a,b,c;  loop (a,a,q) q ODD;  P_b={(a,b,tb),(a,b,tb+db)} db ODD;
P_c={(a,c,tc),(a,c,tc+dc)} dc ODD;  h=(b,c,r).
Pro's claims:
  (S1) core L u Pb u Pc (5 edges) has generic rho_{k/2} rank 5.
  (S2) full graph rank 5 (FLEXIBLE) iff  {tc,tc+dc} == {tb+r, tb+db+r}  (unordered, mod k);
       else rank 6 (RIGID).
  (FP) rank 5  iff  exactly TWO of the four selector triangles (one Pb edge, one Pc edge, h)
       are BALANCED and they form a perfect matching between Pb and Pc  (== profile-visible).
We test (S1),(S2),(FP) over the ENTIRE k=8 family, plus k=10,12 generality (d!=k/2 for k=10).
"""
import sys, itertools
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
import sympy as sp
from cn_strong_collision import num_rank, strong_iso
from cn_orbit_lab import orbit_matrix
free = ['a','b','c']

def core(k,q,tb,db,tc,dc):
    return [('a','a',q),('a','b',tb%k),('a','b',(tb+db)%k),('a','c',tc%k),('a','c',(tc+dc)%k)]
def fam(k,q,tb,db,tc,dc,r):
    return core(k,q,tb,db,tc,dc)+[('b','c',r%k)]
def eq8(k,tb,db,tc,dc,r):
    return {tc%k,(tc+dc)%k} == {(tb+r)%k,(tb+db+r)%k}
def selector(k,tb,db,tc,dc,r):
    bal=[(ib,ic) for ib,gb in enumerate([tb%k,(tb+db)%k])
                  for ic,gc in enumerate([tc%k,(tc+dc)%k]) if (gb+r-gc)%k==0]
    matching = (len(bal)==2 and len({b for b,_ in bal})==2 and len({c for _,c in bal})==2)
    return len(bal), matching

def sweep(k, odd):
    tot=core_bad=rank_bad=crit_bad=fp_bad=0; flex=rigid=0
    bad_examples=[]
    for q in odd:
        for tb in range(k):
            for db in odd:
                for tc in range(k):
                    for dc in odd:
                        for r in range(k):
                            tot+=1
                            rc = num_rank(core(k,q,tb,db,tc,dc), free, k//2)
                            rf = num_rank(fam(k,q,tb,db,tc,dc,r), free, k//2)
                            pred = eq8(k,tb,db,tc,dc,r)
                            nbal,match = selector(k,tb,db,tc,dc,r)
                            if rc != 5: core_bad+=1
                            if rf not in (5,6): rank_bad+=1
                            if (rf==5) != pred:
                                crit_bad+=1
                                if len(bad_examples)<3: bad_examples.append((q,tb,db,tc,dc,r,rf,pred))
                            if (rf==5) != (nbal==2 and match): fp_bad+=1
                            flex+= (rf==5); rigid+= (rf==6)
    print(f"  k={k}: {tot} family members ({flex} flex / {rigid} rigid)")
    print(f"    (S1) core rank!=5      : {core_bad}   (expect 0)")
    print(f"    (S2) rank not in {{5,6}} : {rank_bad}   (expect 0)")
    print(f"    (S2) rank5 != criterion: {crit_bad}   (expect 0)  {'BADEX:'+str(bad_examples) if bad_examples else ''}")
    print(f"    (FP) rank5 != 2-bal-matching fingerprint: {fp_bad}   (expect 0)")
    return crit_bad==0 and core_bad==0 and rank_bad==0 and fp_bad==0

print("="*72); print("EXHAUSTIVE k=8 affine-transfer family (q,db,dc odd)"); print("="*72)
ok8 = sweep(8, (1,3,5,7))

print("\n"+"="*72); print("exact sympy anchor on representatives"); print("="*72)
for (q,tb,db,tc,dc,r,tag) in [(5,6,1,6,1,0,'V1 proven hub -> FLEX(5)'),
                               (5,6,1,6,3,0,'Pc diff -> RIGID(6)'),
                               (1,0,1,0,1,0,'tb=tc -> FLEX(5)'),
                               (3,0,1,2,1,0,'shifted by r=0, Pc!=Pb -> RIGID(6)')]:
    E=fam(8,q,tb,db,tc,dc,r)
    p={v:sp.Matrix(list(sp.symbols(f"x_{v} y_{v}",real=True))) for v in free}
    ex=sp.simplify(orbit_matrix(8,E,free,p,4)).rank()
    print(f"  {tag:32}: exact rank {ex}  (eq8={eq8(8,tb,db,tc,dc,r)})")

print("\n"+"="*72); print("COROLLARY: no STRONG pair flex<->rigid inside the family (fingerprint visible)"); print("="*72)
Flex = fam(8,5,6,1,6,1,0)               # V1 flexible
Rig  = fam(8,5,6,1,6,3,0)               # rigid sibling (Pc differs)
print(f"  flex V1 rank {num_rank(Flex,free,4)} / rigid sibling rank {num_rank(Rig,free,4)}")
print(f"  strong-iso (profile-preserving edge bijection) between them? {strong_iso(Flex,Rig) is not None}  (expect False)")

print("\n"+"="*72); print("k=10,12 generality (k=10 excludes d=k/2=5)"); print("="*72)
ok10 = sweep(10, (1,3,7,9))   # odd, != 5 (k=10 == 2 mod 4 caveat)
ok12 = sweep(12, (1,5,7,11))  # odd subset for speed

print("\nRESULT: Pro affine-transfer theorem verified k=8:", ok8, " k=10:", ok10, " k=12:", ok12)
