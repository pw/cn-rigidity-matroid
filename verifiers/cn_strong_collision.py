#!/usr/bin/env python3
"""
cn_strong_collision.py -- the decisive compute move for brief #4.

Pro's F,R are WEAKLY count-indistinguishable (same MULTISET of subgraph profiles) but
NOT strongly: there is no profile-preserving EDGE bijection (Boolean-lattice iso). The
real La Porta-Schulze counts are gain-sparsity MATROID ranks -- lattice-sensitive, they
read containment, not just the bag of profiles. So "no count characterises rho_{k/2}"
needs a STRONG pair: two graphs related by a profile-preserving edge bijection (==
isomorphic profiled subgraph-lattices) yet differing in rho_4 generic rank.

This searches small C_8 gain graphs for such a STRONG pair.
  - WITNESS found  => conjecture TRUE, airtight against ANY lattice/matroid count.
  - none up to size => evidence the lattice count characterises small cases (Task B),
                       and that the single-loop-collapse mechanism cannot be strong-matched.
"""
import sys, itertools
sys.path.insert(0, '/home/exedev/MathDyad/rigidity')
from collections import Counter, defaultdict
from cn_gain_sparsity import gain_order, proper_near_balanced, _verts_of, passes_thm76, zkj_matroid_rank
from cn_enumerate import num_rank, edge_menu, is_connected, _validate_numrank, _canon

K = 8

def prof(E):
    V = _verts_of(E); order = gain_order(E, set(), K)
    return (len(E), len(V), order == 1, order, proper_near_balanced(E, set(), K))

def weak_key(edges):
    """canonical multiset of subgraph profiles over ALL edge-subsets (label-free)."""
    subs = []
    for r in range(len(edges)+1):
        for s in itertools.combinations(range(len(edges)), r):
            subs.append(prof([edges[i] for i in s]))
    return tuple(sorted(Counter(subs).items()))

def strong_iso(EA, EB):
    """exists edge bijection EA->EB preserving the profile of EVERY subset?"""
    if len(EA) != len(EB): return None
    idxB = list(range(len(EB)))
    for perm in itertools.permutations(idxB):
        ok = True
        for r in range(len(EA)+1):
            for s in itertools.combinations(range(len(EA)), r):
                pa = prof([EA[i] for i in s])
                pb = prof([EB[perm[i]] for i in s])
                if pa != pb: ok = False; break
            if not ok: break
        if ok: return perm
    return None

def search(n, m, source=None, prefilter_countrigid=False, note=""):
    verts = [chr(ord('a')+i) for i in range(n)]
    if source is None:
        source = itertools.combinations(edge_menu(verts), m)
    graphs = []  # (edges, A4, P4, flex4, passes76, wkey)
    seen = set(); scanned = 0; kept = 0
    for combo in source:
        edges = list(combo)
        c = _canon(edges)
        if c in seen: continue
        seen.add(c)
        if not is_connected(edges, verts): continue
        scanned += 1
        if scanned % 100000 == 0:
            print(f"    ...scanned {scanned}, kept {kept}", flush=True)
        # a STRONG-witness pair has BOTH members count-rigid (same profiled poset =>
        # same count verdict), so we may pre-filter to count-rigid graphs. Big speedup.
        if prefilter_countrigid and not passes_thm76(edges, set(), K):
            continue
        kept += 1
        A4 = num_rank(edges, verts, 4)
        P4 = zkj_matroid_rank(edges, set(), K, 4)
        graphs.append((edges, A4, P4, A4 < P4, None, weak_key(edges)))
    if note:
        print(f"  [{note}: scanned {scanned} connected, kept {kept}]")
    # group by weak key
    groups = defaultdict(list)
    for g in graphs: groups[g[5]].append(g)
    mixed = {k: v for k, v in groups.items() if len({g[1] for g in v}) > 1}  # differing A4
    print(f"\n=== n={n}, |E|={m}: {len(graphs)} connected graphs, "
          f"{len(groups)} weak-profile classes, {len(mixed)} classes with MIXED rho_4 rank ===")
    witnesses = []
    weak_only = []
    for k, members in mixed.items():
        for ga, gb in itertools.combinations(members, 2):
            if ga[1] == gb[1]: continue           # same rank, skip
            iso = strong_iso(ga[0], gb[0])
            rec = (ga, gb, iso)
            if iso is not None:
                witnesses.append(rec)
            else:
                weak_only.append(rec)
    print(f"  mixed-rank weak-collision PAIRS: {len(witnesses)+len(weak_only)} "
          f"(STRONG/edge-bijection: {len(witnesses)}, weak-only like F,R: {len(weak_only)})")
    # report a couple of weak-only specimens (these are F,R-type: count-blind but lattice-visible)
    for ga, gb, _ in weak_only[:3]:
        print(f"    weak-only: A4={ga[1]} {ga[0]}")
        print(f"               A4={gb[1]} {gb[0]}  (count P4 {ga[2]}/{gb[2]}, pass76 "
              f"{passes_thm76(ga[0],set(),K)}/{passes_thm76(gb[0],set(),K)})")
    if witnesses:
        print("  *** STRONG WITNESS (conjecture TRUE, airtight vs lattice counts): ***")
        for ga, gb, iso in witnesses[:3]:
            print(f"    A4={ga[1]} {ga[0]}  <==edge-bij==>  A4={gb[1]} {gb[0]}")
    return witnesses, weak_only

def adjudicate_pair(name, free_a, EA, free_b, EB, beta=None):
    """Full exact adjudication of a candidate Task-A' pair (use on Pro's AND Codex's
    round-5 returns -- identical treatment). beta: optional claimed edge bijection as a
    list s.t. EB[beta[i]] is the partner of EA[i]; we VALIDATE it (don't trust it)."""
    print("="*72); print(f"ADJUDICATE PAIR: {name}"); print("="*72)
    rA = {j: num_rank(EA, free_a, j) for j in range(2, K-1)}
    rB = {j: num_rank(EB, free_b, j) for j in range(2, K-1)}
    PA = {j: zkj_matroid_rank(EA, set(), K, j) for j in range(2, K-1)}
    PB = {j: zkj_matroid_rank(EB, set(), K, j) for j in range(2, K-1)}
    diff = [j for j in rA if rA[j] != rB[j]]
    print(f"  G  ranks {rA}  | count P {PA} | passes76 {passes_thm76(EA,set(),K)}")
    print(f"  G' ranks {rB}  | count P {PB} | passes76 {passes_thm76(EB,set(),K)}")
    print(f"  blocks where actual rank DIFFERS: {diff}  "
          f"(flex/rigid split needs exactly this to be non-empty)")
    weak = (weak_key(EA) == weak_key(EB))
    print(f"  WEAK (multiset profiles equal): {weak}")
    # validate a claimed beta, if any
    beta_ok = None
    if beta is not None:
        beta_ok = True
        for r in range(len(EA)+1):
            for s in itertools.combinations(range(len(EA)), r):
                if prof([EA[i] for i in s]) != prof([EB[beta[i]] for i in s]):
                    beta_ok = False; break
            if not beta_ok: break
        print(f"  claimed beta is a valid profile-preserving EDGE bijection: {beta_ok}")
    found = strong_iso(EA, EB)   # brute-force, independent of claimed beta
    print(f"  STRONG (some edge bijection / lattice iso EXISTS): {found is not None}")
    genuine = (found is not None) and (len(diff) > 0)
    print("-"*72)
    if genuine:
        print(f"  *** GENUINE STRONG WITNESS -> insufficiency conjecture TRUE (airtight vs"
              f" lattice/matroid counts). differ at rho_{diff}. ***")
    elif weak and len(diff) > 0:
        print(f"  WEAK-ONLY (F,R-type): defeats multiset-symmetric counts, NOT lattice counts."
              f" Conjecture NOT settled by this pair.")
    elif len(diff) == 0:
        print("  NOT A SPLIT: both same rank everywhere -> not a rigid/flexible pair.")
    else:
        print("  profiles DIFFER -> a count CAN distinguish; not an indistinguishable pair.")
    return {"diff": diff, "weak": weak, "strong": found is not None, "beta_ok": beta_ok, "genuine": genuine}

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        # validate the adjudicator on the round-4 pair: weak yes, strong no, differ@4
        F = [('a','a',1),('a','a',3),('b','b',2),('a','b',0)]
        R = [('A','A',1),('A','A',2),('B','B',3),('A','B',0)]
        v = adjudicate_pair("round-4 F,R control", ['a','b'], F, ['A','B'], R)
        assert v == {"diff":[4],"weak":True,"strong":False,"beta_ok":None,"genuine":False}, v
        print("\nADJUDICATOR SELF-TEST PASS (weak yes / strong no / split@rho_4).")
        sys.exit(0)
    print("validating fast rank vs exact controls...")
    assert _validate_numrank(), "num_rank disagrees -- abort"
    print("validated.\n")
    # control: confirm Pro's F,R are weak-collision but NOT strong-iso
    F = [('a','a',1),('a','a',3),('b','b',2),('a','b',0)]
    R = [('A','A',1),('A','A',2),('B','B',3),('A','B',0)]
    print(f"CONTROL F,R: same weak key? {weak_key(F)==weak_key(R)};  "
          f"strong-iso (edge bij)? {strong_iso(F,R) is not None}  (expect True, then False)")
    print(f"           A4(F)={num_rank(F,['a','b'],4)}  A4(R)={num_rank(R,['A','B'],4)}")
    which = sys.argv[1] if len(sys.argv) > 1 else "2"
    if "2" in which:
        # decisive small search: does a STRONG mixed-rank pair exist at n=2?
        search(2, 4)
    if "3" in which:
        # n=3, m=6: restrict to the Pro-loop-repair-surviving subspace -- this is the
        # affine-transfer region (the only place a strong witness can live; the single-
        # loop-collapse mechanism provably cannot strong-match: an order-8 loop must be
        # ODD => collapses, and no even gain generates Z_8, so a profile-matched partner
        # repeats the collapse). count-rigid pre-filter. HONEST SCOPE: does NOT cover
        # n=3 graphs with same-parity loop pairs (those can't be strong witnesses anyway).
        from cn_enumerate import gen_repair_surviving
        verts3 = ['a','b','c']
        search(3, 6, source=gen_repair_surviving(verts3, 6),
               prefilter_countrigid=True, note="n=3 repair-surviving, count-rigid")
