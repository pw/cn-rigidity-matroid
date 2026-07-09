#!/usr/bin/env python3
"""
cn_signed_split.py -- detector for Pro's SIGNED-SPLIT-CLOSURE fingerprint + census.

A gain graph G has the fingerprint iff it contains a subgraph Y that is proper-near-
balanced (base v, balancing element delta) whose BALANCED SPLIT graph Y^ (split v into
v0,v1; balanced non-base edges -> ordinary edges; base-incident residual-0 -> v0,
residual-delta -> v1; a residual-delta loop -> edge v0v1) is generically RIGID (Laman),
AND G has a loop z at v with z = delta (mod 2)  [parity-matched base loop].

Per Pro (round 5, verified k=8/10/12) this fingerprint captures BOTH known mechanisms:
  single-loop collapse (Y = one loop, split K_2) and affine-transfer (Y = hub-loop,
  split K_4 - e Laman-tight). The GLOBAL LEMMA (brief #6) = does it capture ALL
  rho_{k/2} dependencies?  Census test: any count-rigid rho_{k/2}-FLEXIBLE graph WITHOUT
  the fingerprint = a Fork-C counterexample (new mechanism) found by compute.
"""
import sys, itertools
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
from math import gcd
from cn_gain_sparsity import gain_order, is_balanced, _verts_of, passes_thm76, zkj_matroid_rank
from cn_enumerate import num_rank, edge_menu, is_connected, _canon, gen_repair_surviving
K = 8

# ---------- ordinary (2,3) generic rigidity (Laman) ----------
def _23_sparse(edges, verts):
    """every subset E' on V' (>=2 vtx) has |E'| <= 2|V'|-3 ; loops disallowed (count as 2|V'|-3 breach)."""
    es = list(edges)
    for r in range(1, len(es)+1):
        for sub in itertools.combinations(es, r):
            V = set()
            for (u,v) in sub: V.add(u); V.add(v)
            if any(u==v for (u,v) in sub): return False
            if len(V) >= 2 and len(sub) > 2*len(V)-3: return False
    return True

def laman_rigid(verts, edges):
    """generic planar rigidity = (2,3)-matroid rank == 2|V|-3 (greedy)."""
    V = list(verts)
    if len(V) == 1: return True          # single vertex: trivially rigid
    basis = []
    for e in edges:
        if _23_sparse(basis+[e], V): basis.append(e)
    return len(basis) == 2*len(V)-3

# ---------- proper-near-balanced WITNESS (base, delta, potentials, base-shift s) ----------
def _res_to_base(e, base, pot, s, k):
    """switched gain of base-incident edge e, oriented TO base, with base potential = s.
    loops are unaffected by the base shift; non-loop base edges shift by -s."""
    u, v, g = e
    if u == base and v == base: return g % k
    if v == base:               return (pot[u] + g - s) % k          # u->base
    return (pot.get(v, 0) - g - s) % k                                # base->v, reversed

def pnb_witness(edges, k):
    """return (base, delta, pot, s) if `edges` is proper-near-balanced, else None. pot switches
    all NON-base edges to gain 0; with base potential s, base-incident residuals lie in {0,+-delta}.
    NOTE: sweeps the base-vertex switch s (the bug the first version missed -> couldn't find the
    affine-transfer 5-edge core, whose residuals {1,2} only become {0,1} after a base shift)."""
    if not edges: return None
    n = gain_order(edges, set(), k)
    if n == 1 or n in (2,3): return None
    V = _verts_of(edges)
    for base in V:
        non_v = [(u,v,g) for (u,v,g) in edges if u!=base and v!=base]
        if not is_balanced(non_v, set(), k): continue       # non-base must switch to all-id
        pot = {x:0 for x in V}; parent = {x:x for x in V}
        def find(x):
            while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
            return x
        ok=True
        for (u,v,g) in non_v:
            if u==v:
                if g%k!=0: ok=False; break
                continue
            ru,rv=find(u),find(v)
            if ru!=rv:
                shift=(pot[u]+g-pot[v])%k
                for x in V:
                    if find(x)==rv: pot[x]=(pot[x]+shift)%k
                parent[rv]=ru
        if not ok: continue
        binc = [e for e in edges if e[0]==base or e[1]==base]
        for s in range(k):
            res = {_res_to_base(e, base, pot, s, k) for e in binc}
            nz = {r for r in res if r != 0}
            if not nz: continue
            for delta in range(1,k):
                if nz <= {delta%k, (k-delta)%k}:
                    return (base, delta, pot, s)
    return None

# ---------- build the balanced split graph Y^ and test rigidity ----------
def split_rigid(Y, base, delta, pot, s, k):
    verts = _verts_of(Y); split=[v for v in verts if v!=base]+['v0','v1']
    edges=[]
    for e in Y:
        u,v,g = e
        if u!=base and v!=base:
            edges.append((u,v))                              # balanced non-base -> ordinary edge
        elif u==base and v==base:                            # loop at base
            r=_res_to_base(e, base, pot, s, k)
            if r in (delta%k, (k-delta)%k): edges.append(('v0','v1'))
        else:
            r=_res_to_base(e, base, pot, s, k); other = u if v==base else v
            edges.append((other, 'v1' if r in (delta%k,(k-delta)%k) else 'v0'))
    return laman_rigid(split, edges)

# ---------- the fingerprint ----------
def has_signed_split_fingerprint(G, k):
    """does G contain a pnb core Y (rigid split) + a parity-matched base loop NOT IN Y?"""
    for r in range(1, len(G)+1):
        for Ytup in itertools.combinations(range(len(G)), r):
            Y = [G[i] for i in Ytup]; Yset = set(Ytup)
            w = pnb_witness(Y, k)
            if not w: continue
            base, delta, pot, s = w
            if not split_rigid(Y, base, delta, pot, s, k): continue
            # parity-matched base loop that is a DISTINCT edge of G (not part of the core Y)
            for i,(u,v,g) in enumerate(G):
                if i in Yset or u!=base or v!=base: continue
                if (g - delta) % 2 == 0:
                    return (Y, base, delta, g)
    return None

# ---------- validation on the two KNOWN mechanisms ----------
def _validate():
    F = [('a','a',1),('a','a',3),('b','b',2),('a','b',0)]     # two odd loops at a
    V1 = [('a','a',5),('a','b',6),('a','b',7),('a','c',6),('a','c',7),('b','c',0)]  # affine-transfer
    fF = has_signed_split_fingerprint(F, K)
    fV = has_signed_split_fingerprint(V1, K)
    R = [('a','a',1),('a','a',2),('b','b',3),('a','b',0)]     # odd+even loops (RIGID, count-rigid)
    fR = has_signed_split_fingerprint(R, K)
    print(f"  F  (two odd loops, FLEX)    : fingerprint={bool(fF)}  core={fF[0] if fF else '-'} loop z={fF[3] if fF else '-'}")
    print(f"  V1 (affine-transfer, FLEX)  : fingerprint={bool(fV)}  core_size={len(fV[0]) if fV else '-'} (expect 5) loop z={fV[3] if fV else '-'}")
    print(f"  R  (odd+even loops, RIGID)  : fingerprint={bool(fR)}  (expect False -- it's rigid, no collapse)")
    # STRICT: F & V1 detected via NON-degenerate cores (closure loop distinct from core), R free.
    ok = (bool(fF) and bool(fV) and len(fV[0])>=5 and not bool(fR))
    print(f"  STRICT VALIDATION: {'PASS' if ok else 'FAIL'}  (V1 via real 5-edge core, R fingerprint-free)")
    return ok

def census(n, repair_only=False):
    from cn_enumerate import enumerate_counterexamples
    verts, scanned, flexible, cexs = enumerate_counterexamples(n, repair_only=repair_only)
    free_free=0; freelist=[]
    for edges, flexb, surv in cexs:
        if not has_signed_split_fingerprint(edges, K):
            free_free+=1; freelist.append((edges, flexb))
    tag = " [repair-surviving subspace]" if repair_only else ""
    print(f"\n=== CENSUS n={n}{tag}: {len(cexs)} count-rigid rho_4-flexible graphs ===")
    print(f"  fingerprint-FREE (Fork-C counterexamples): {free_free}")
    if freelist:
        print("  *** FORK-C CANDIDATES (flexible, count-rigid, NO signed-split fingerprint): ***")
        for edges, flexb in freelist[:8]:
            print(f"    flex@{flexb}: {edges}")
    else:
        print("  -> every counterexample carries the signed-split fingerprint (Fork-P evidence at this size).")
    return freelist

# ---------- MATROID-CLOSURE capture (brief #7): direct fingerprint OR two same-parity ----------
# split-rigid cores sharing a base (the loop-free D pattern). Approximates R_{k/2}-dependence.
def _split_rigid_cores(G, k):
    cores=[]
    for r in range(1, len(G)+1):
        for idx in itertools.combinations(range(len(G)), r):
            Y=[G[i] for i in idx]
            w=pnb_witness(Y, k)
            if not w: continue
            base, delta, pot, s = w
            if split_rigid(Y, base, delta, pot, s, k):
                cores.append((frozenset(idx), base, delta % 2))
    return cores

def has_closure_capture(G, k):
    """R_{k/2}-closure capture: a direct signed-split fingerprint, OR two edge-disjoint
    same-base same-parity split-rigid cores (the loop-free two-core D pattern)."""
    if has_signed_split_fingerprint(G, k): return ('direct',)
    cores=_split_rigid_cores(G, k)
    for i in range(len(cores)):
        for j in range(i+1, len(cores)):
            (A,bi,pi),(B,bj,pj)=cores[i],cores[j]
            if bi==bj and pi==pj and A.isdisjoint(B):
                return ('two-core', bi, pi)
    return None

def census_closure(n, repair_only=False):
    from cn_enumerate import enumerate_counterexamples
    verts, scanned, flexible, cexs = enumerate_counterexamples(n, repair_only=repair_only)
    escapes=[(E,fb) for E,fb,surv in cexs if not has_closure_capture(E, K)]
    tag=" [repair-surviving]" if repair_only else ""
    print(f"\n=== CLOSURE CENSUS n={n}{tag}: {len(cexs)} count-rigid rho_4-flex graphs ===")
    print(f"  escape the matroid-CLOSURE (Fork-C2 candidates): {len(escapes)}")
    for E,fb in escapes[:8]: print(f"    *** ESCAPE flex@{fb}: {E}")
    if not escapes: print("  -> closure captures every counterexample (Fork-B evidence at this size).")
    return escapes

if __name__ == '__main__':
    print("="*72); print("VALIDATE signed-split detector on known mechanisms"); print("="*72)
    if not _validate():
        print("detector NOT validated -- not running census"); sys.exit(1)
    census(2)
    # validate closure-capture on D (loop-free two-core, must be captured), then census
    D=[('a','b1',0),('a','b1',1),('a','c1',0),('a','c1',1),('b1','c1',0),
       ('a','b2',0),('a','b2',3),('a','c2',0),('a','c2',3),('b2','c2',0)]
    print(f"\nclosure-capture(D) [loop-free 2-core]: {has_closure_capture(D, K)}  (expect ('two-core',...))")
    census_closure(2)
    census_closure(3, repair_only=True)
