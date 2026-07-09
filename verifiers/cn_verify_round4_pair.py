#!/usr/bin/env python3
"""
cn_verify_round4_pair.py -- VERIFY Pro's brief #4 Task-A return (count-indistinguishable
rho_4-rigid/flexible pair F,R at k=8) exactly, our side.

Pro's claim:
  F (flexible, rho_4 rank 3): loops a:{1,3}, loop b:{2}, edge a->b:0
  R (rigid,    rho_4 rank 4): loops a:{1,2}, loop b:{3}, edge a->b:0
  count-INDISTINGUISHABLE via a subgraph bijection that SWAPS {1,3}<->{1,2}
  (NOT an edge bijection -- Pro flags this).

We check, against the validated engines:
  (1) Engine A ranks of F,R at every middle block j=2..6.
  (2) Engine B: do BOTH pass Thm 7.6 (count says RIGID for both)? P_4 of each.
  (3) full 16-subgraph profile MULTISETS of F and R -- equal? (weak/brief notion)
  (4) Pro's explicit bijection Phi-hat -- profile-preserving subgraph by subgraph?
  (5) does ANY edge bijection F->R preserve all subgraph profiles? (strong/lattice
      notion = what "no count characterises" actually needs). Expect NO.
"""
import sys, itertools
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
import sympy as sp
from cn_orbit_lab import orbit_matrix
from cn_gain_sparsity import (gain_order, is_balanced, proper_near_balanced,
                              passes_thm76, zkj_matroid_rank, _verts_of)
from cn_adjudicate import _generic_rank, cover_is_bipartite

K = 8

# ---- the two graphs, edges labelled so we can track the bijection ----
# label -> (u, v, gain)
F = {'l1': ('a','a',1), 'l3': ('a','a',3), 'l2': ('b','b',2), 'e': ('a','b',0)}
R = {'L1': ('A','A',1), 'L2': ('A','A',2), 'L3': ('B','B',3), 'E': ('A','B',0)}
F_free, R_free = ['a','b'], ['A','B']

def edges_of(graph, labels):
    return [graph[l] for l in labels]

def profile(graph, labels):
    """Combinatorial profile the brief's count may read, for the subgraph on `labels`."""
    E = edges_of(graph, labels)
    V = _verts_of(E)
    order = gain_order(E, set(), K)           # |<X>|
    bal = (order == 1)
    pnb = proper_near_balanced(E, set(), K)
    return (len(E), len(V), 0, bal, order, pnb)   # (|E|,|V|,|V0|,balanced,order,pnb)

def all_subsets(labels):
    for r in range(len(labels)+1):
        for s in itertools.combinations(labels, r):
            yield frozenset(s)

print("="*72); print("(1) ENGINE A -- exact orbit-matrix ranks, all middle blocks j=2..6"); print("="*72)
def ranks(graph, free, name):
    p = {v: sp.Matrix(list(sp.symbols(f"x_{v} y_{v}", real=True))) for v in free}
    out = {}
    for j in range(2, K-1):
        M = orbit_matrix(K, list(graph.values()), free, p, j)
        rg = _generic_rank(M)
        try: rs = sp.simplify(M).rank()
        except Exception: rs = rg
        r = max(rg, rs)
        out[j] = r
        tag = " <== rho_{k/2}" if j == K//2 else ""
        print(f"  {name}  rho_{j}: rank {r} / 4 {'FLEXIBLE' if r<4 else 'full   '}{tag}")
    return out
rF = ranks(F, F_free, "F")
rR = ranks(R, R_free, "R")
print(f"\n  -> F rho_4 = {rF[4]} (Pro: 3),  R rho_4 = {rR[4]} (Pro: 4)")
print(f"  -> differ ONLY at rho_4? {all(rF[j]==rR[j] for j in range(2,K-1) if j!=4) and rF[4]!=rR[4]}")

print("\n"+"="*72); print("(2) ENGINE B -- does the COUNT say RIGID for BOTH? (=> can't distinguish)"); print("="*72)
pF = passes_thm76(list(F.values()), set(), K)
pR = passes_thm76(list(R.values()), set(), K)
PF = zkj_matroid_rank(list(F.values()), set(), K, 4)
PR = zkj_matroid_rank(list(R.values()), set(), K, 4)
print(f"  F: passes Thm 7.6 = {pF}; count-predicted rho_4 rank P_4 = {PF}")
print(f"  R: passes Thm 7.6 = {pR}; count-predicted rho_4 rank P_4 = {PR}")
print(f"  cover bipartite?  F={cover_is_bipartite(list(F.values()),F_free,K)}  R={cover_is_bipartite(list(R.values()),R_free,K)}")
print(f"  -> count verdict identical (both rigid)? {pF and pR and PF==PR}")
print(f"  -> yet actual ranks differ: A_4(F)={rF[4]} != A_4(R)={rR[4]}")

print("\n"+"="*72); print("(3) full 16-subgraph PROFILE MULTISETS -- equal? (brief's weak notion)"); print("="*72)
from collections import Counter
profF = Counter(profile(F, list(s)) for s in all_subsets(list(F)))
profR = Counter(profile(R, list(s)) for s in all_subsets(list(R)))
print("  profile = (|E|,|V|,|V0|,balanced,|<X>|,proper-near-bal)")
multiset_equal = (profF == profR)
print(f"  multisets equal? {multiset_equal}")
if not multiset_equal:
    print("  ONLY-IN-F:", profF - profR)
    print("  ONLY-IN-R:", profR - profF)
else:
    for prof, c in sorted(profF.items()):
        print(f"    x{c}  {prof}")

print("\n"+"="*72); print("(4) Pro's explicit bijection Phi-hat -- profile-preserving per subgraph?"); print("="*72)
# Phi on loop-subsets (gain labels), then bridge maps e->E:
phi_loops = {
    frozenset():            frozenset(),
    frozenset({'l1'}):      frozenset({'L1'}),
    frozenset({'l2'}):      frozenset({'L2'}),
    frozenset({'l3'}):      frozenset({'L3'}),
    frozenset({'l1','l3'}): frozenset({'L1','L2'}),   # <-- the SWAP {1,3}->{1',2'}
    frozenset({'l1','l2'}): frozenset({'L1','L3'}),
    frozenset({'l2','l3'}): frozenset({'L2','L3'}),
    frozenset({'l1','l2','l3'}): frozenset({'L1','L2','L3'}),
}
def phi_hat(S):
    S = set(S); has_e = 'e' in S
    base = phi_loops[frozenset(S - {'e'})]
    return frozenset(set(base) | ({'E'} if has_e else set()))
all_ok = True
for S in all_subsets(list(F)):
    T = phi_hat(S)
    pS, pT = profile(F, list(S)), profile(R, list(T))
    ok = (pS == pT)
    all_ok &= ok
    if not ok:
        print(f"  MISMATCH  F{sorted(S)} {pS}  ->  R{sorted(T)} {pT}")
print(f"  Phi-hat is a profile-preserving bijection on all 16 subgraphs? {all_ok}")

print("\n"+"="*72); print("(5) does ANY EDGE bijection F->R preserve all subgraph profiles? (strong notion)"); print("="*72)
Flabels, Rlabels = list(F), list(R)
strong_exists = None
for perm in itertools.permutations(Rlabels):
    bij = dict(zip(Flabels, perm))
    good = True
    for S in all_subsets(Flabels):
        T = frozenset(bij[x] for x in S)
        if profile(F, list(S)) != profile(R, list(T)):
            good = False; break
    if good:
        strong_exists = bij; break
print(f"  edge-bijection (lattice/Boolean-iso) preserving all profiles exists? {strong_exists is not None}")
if strong_exists is None:
    # show the obstruction: the order-8 two-loop set that is single-vertex in F
    s = frozenset({'l1','l3'})
    print(f"    obstruction: F{sorted(s)} has profile {profile(F,list(s))} (|V|=1, order 8);")
    print(f"    the only order-8 two-loop sets in R living on ONE vertex is {{L1,L2}} (gains 1,2),")
    print(f"    so any edge map must send the gain-8 loops l1,l3 (both at a) to L1,L3 -- but those")
    print(f"    sit on DIFFERENT vertices in R: profile(R,[L1,L3]) = {profile(R,['L1','L3'])} (|V|=2). Clash.")

print("\n"+"="*72); print("SUMMARY"); print("="*72)
print(f"  A_4(F)={rF[4]} flexible, A_4(R)={rR[4]} rigid (Engine A, exact)         : {rF[4]==3 and rR[4]==4}")
print(f"  both pass Thm 7.6 / P_4 equal (LP-S count can't tell them apart)  : {pF and pR and PF==PR}")
print(f"  16-subgraph profile MULTISETS equal (weak/brief Task A met)       : {multiset_equal}")
print(f"  Pro's Phi-hat valid profile bijection                            : {all_ok}")
print(f"  STRONG (edge-bijection/lattice) indistinguishability             : {strong_exists is not None}")
