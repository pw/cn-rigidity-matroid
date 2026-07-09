#!/usr/bin/env python3
"""
cn_enumerate.py  --  exhaustive hunt over small C_8 gain graphs for GENUINELY-NEW
mechanism counterexamples (beyond the single-vertex odd-loop collapse), and an
empirical test of Pro's repair conjecture.  The verifier seat's independent compute
while the cold reasoner works (the "compute overrules brainstorm" move).

Fast numerical orbit-matrix rank (numpy SVD) for enumeration speed, VALIDATED against
the exact sympy engine (cn_orbit_lab) on every known case before being trusted.
Count side = exact Engine B (cn_gain_sparsity.passes_thm76).

A counterexample = passes all Thm 7.6 counts (count predicts RIGID) yet some block
2<=j<=k-2 is rank-deficient (FLEXIBLE).  We classify each by loop structure and test
Pro's repair bound: "<=1 odd loop and <=1 even loop per vertex used in an independent
rho_{k/2} certificate."  A counterexample SATISFYING that bound has a NEW mechanism
(non-loop / multi-vertex) -> Pro's loop-repair is insufficient (supports impossibility).
"""
import numpy as np
from itertools import combinations
from cn_gain_sparsity import passes_thm76, zkj_matroid_rank
from cn_orbit_lab import orbit_matrix as exact_orbit_matrix, exact_rank, rho_j_isostatic_target

K = 8

# ---------- fast numerical orbit matrix + rank ----------
def _rot(power):
    th = 2 * np.pi * power / K
    c, s = np.cos(th), np.sin(th)
    return np.array([[c, -s], [s, c]])

def _rho(j, power):
    return np.exp(2j * np.pi * j * power / K)

def _omatrix(edges, free, P, j):
    col = {v: 2 * i for i, v in enumerate(free)}
    W = 2 * len(free)
    rows = []
    for (u, v, g) in edges:
        row = np.zeros(W, dtype=complex)
        if u != v:
            pu, pv = P[u], P[v]
            bu = pu - _rot(g) @ pv
            bv = _rho(j, g) * (pv - _rot(-g) @ pu)
            row[col[u]:col[u] + 2] = bu
            row[col[v]:col[v] + 2] = bv
        else:
            pu = P[u]
            row[col[u]:col[u] + 2] = pu + _rho(j, g) * pu - _rot(g) @ pu - _rho(j, g) * (_rot(-g) @ pu)
        rows.append(row)
    return np.array(rows, dtype=complex)

def num_rank(edges, free, j, trials=4):
    """Fast numeric rho_j orbit rank. WARNING: HARDCODED to K=8 (module global in
    _rot/_rho). VALIDATED at k=8 only -- it SILENTLY computes the k=8 matrix for any
    input. For k>=10 use the exact engine cn_orbit_lab.orbit_matrix(k,...) instead.
    The assert below tripwires the common misuse (gains >=8 only occur at k>=10).
    [Specimen 2026-06-18: misused on k=10/12 -> 4640+ phantom 'divergences'.]"""
    assert all(abs(g) < K for (_u, _v, g) in edges), (
        f"num_rank hardcodes K={K}; |gain|>={K} indicates k>={K+2} misuse -- "
        f"use cn_orbit_lab.orbit_matrix(k,...) (exact) for k>=10")
    best = 0
    for t in range(trials):
        rng = np.random.default_rng(7919 + 31 * t)
        P = {v: rng.standard_normal(2) for v in free}
        M = _omatrix(edges, free, P, j)
        if M.size == 0:
            r = 0
        else:
            s = np.linalg.svd(M, compute_uv=False)
            tol = max(M.shape) * (s[0] if len(s) else 0.0) * 1e-9
            r = int((s > max(tol, 1e-12)).sum())
        best = max(best, r)
    return best

# ---------- validate numerical rank vs KNOWN exact ranks (certified earlier) ----------
def _validate_numrank():
    # exact ranks certified in prior exact-engine runs (cn_orbit_lab / cn_adjudicate):
    expected = [
        ("Fig7a", [('v', 'v', 1), ('v', 'v', 3)], ['v'], {2: 2, 3: 2, 4: 1, 5: 2, 6: 2}),
        ("cand1", [('a', 'a', 1), ('a', 'a', 3), ('b', 'b', 2), ('a', 'b', 0)], ['a', 'b'],
         {2: 4, 3: 4, 4: 3, 5: 4, 6: 4}),
        ("cand2", [('a', 'a', 1), ('a', 'a', 3), ('a', 'b', 0), ('b', 'c', 0), ('c', 'a', 0), ('b', 'c', 2)],
         ['a', 'b', 'c'], {2: 6, 3: 6, 4: 5, 5: 6, 6: 6}),
    ]
    ok = True
    for name, edges, free, exp in expected:
        got = {j: num_rank(edges, free, j) for j in range(2, K - 1)}
        match = (got == exp)
        ok = ok and match
        print(f"  {name}: num {got} vs exact {exp} -> {'OK' if match else 'MISMATCH'}")
    return ok

# ---------- enumeration ----------
def edge_menu(verts):
    """Canonical distinct edges: loops gain in {1,2,3,4}; nonloop (u<v) gain in 0..7."""
    menu = []
    for v in verts:
        for g in (1, 2, 3, 4):
            menu.append((v, v, g))
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            for g in range(K):
                menu.append((verts[i], verts[j], g))
    return menu

def is_connected(edges, verts):
    if len(verts) <= 1:
        return True
    adj = {v: set() for v in verts}
    for (u, v, g) in edges:
        if u != v:
            adj[u].add(v); adj[v].add(u)
    seen = {verts[0]}; stack = [verts[0]]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); stack.append(y)
    return len(seen) == len(verts)

def loop_profile(edges):
    """per-vertex (#odd loops, #even loops)."""
    prof = {}
    for (u, v, g) in edges:
        if u == v:
            o, e = prof.get(u, (0, 0))
            if g % 2 == 1:
                prof[u] = (o + 1, e)
            else:
                prof[u] = (o, e + 1)
    return prof

def survives_pro_loop_repair(edges):
    """True iff no vertex carries >=2 odd loops or >=2 even loops (Pro's loop bound)."""
    for v, (o, e) in loop_profile(edges).items():
        if o >= 2 or e >= 2:
            return False
    return True

def repair_loop_menu():
    """Per-vertex loop-sets surviving Pro's repair: <=1 odd ({1,3}) and <=1 even ({2,4})."""
    out = []
    for o in [(), (1,), (3,)]:
        for e in [(), (2,), (4,)]:
            out.append(o + e)
    return out  # 9 options

def gen_repair_surviving(verts, E):
    """Generate ONLY repair-surviving gain graphs directly (avoids iterating the full
    C(menu,E) space): choose a per-vertex loop-set from the restricted menu, then fill
    with non-loop edges."""
    from itertools import product
    nonloop = [(verts[i], verts[j], g)
               for i in range(len(verts)) for j in range(i + 1, len(verts)) for g in range(K)]
    per_v = repair_loop_menu()
    for loopcfg in product(per_v, repeat=len(verts)):
        loops = [(v, v, g) for v, gains in zip(verts, loopcfg) for g in gains]
        L = len(loops)
        if L > E:
            continue
        for nl in combinations(nonloop, E - L):
            yield loops + list(nl)

def enumerate_counterexamples(n, repair_only=False, edge_count=None):
    """For each connected C_8 gain graph (|E|=edge_count, default 2n): FLEXIBILITY-FIRST
    (cheap numpy) then the expensive exact count check only on flexible graphs."""
    verts = [chr(ord('a') + i) for i in range(n)]
    E = edge_count if edge_count is not None else 2 * n
    source = (gen_repair_surviving(verts, E) if repair_only
              else combinations(edge_menu(verts), E))
    scanned = 0; flexible = 0; cexs = []; seen = 0
    for combo in source:
        edges = list(combo)
        seen += 1
        if seen % 50000 == 0:
            print(f"    ...scanned {seen} graphs, {len(cexs)} cexs so far", flush=True)
        if repair_only and not survives_pro_loop_repair(edges):
            continue
        if not is_connected(edges, verts):
            continue
        scanned += 1
        # CHEAP necessary pre-filter: A_j < 2n (since A_j <= P_j <= 2n, A_j<P_j ⟹ A_j<2n)
        cheap = [j for j in range(2, K - 1) if num_rank(edges, verts, j) < 2 * n]
        if not cheap:
            continue
        # CORRECT test: actual rank A_j < count-predicted matroid rank P_j (expensive)
        flex = [j for j in cheap if num_rank(edges, verts, j) < zkj_matroid_rank(edges, set(), K, j)]
        if not flex:
            continue            # A_j == P_j: count correctly predicts the rank (e.g. S^0 trivial motion)
        flexible += 1
        if not passes_thm76(edges, set(), K):
            continue            # count doesn't even predict rigid overall -> not a CEX
        cexs.append((edges, flex, survives_pro_loop_repair(edges)))
    return verts, scanned, flexible, cexs

def _canon(edges):
    return tuple(sorted(edges))

def run(n, repair_only=False, edge_count=None, max_show=15):
    verts, scanned, flexible, cexs = enumerate_counterexamples(n, repair_only, edge_count)
    E = edge_count if edge_count is not None else 2 * n
    mode = " [repair-surviving graphs only]" if repair_only else ""
    print(f"\n=== n={n} free vertices, |E|={E}{mode} ===")
    print(f"  connected scanned: {scanned}; flexible-in-some-block: {flexible}; "
          f"genuine counterexamples (flex AND count-rigid): {len(cexs)}")
    survivors = [c for c in cexs if c[2]]
    seen = set(); shown = 0
    for edges, flex, surv in cexs:
        if surv or shown < max_show:
            tag = "  <<< SURVIVES Pro loop-repair => NEW MECHANISM" if surv else ""
            print(f"  CEX flex@{flex}: {edges}{tag}")
            shown += 1
    print(f"  -> distinct? surviving Pro's loop-repair: {len(survivors)} "
          f"(of {len(cexs)} counterexamples)")
    return survivors

if __name__ == '__main__':
    import sys
    print("Validating numerical rank vs certified exact ranks:")
    assert _validate_numrank(), "numerical rank disagrees -- abort"
    print("numerical rank VALIDATED.\n")
    which = sys.argv[1] if len(sys.argv) > 1 else "12"
    survs = {}
    if "1" in which:
        survs[1] = run(1)
    if "2" in which:
        survs[2] = run(2)
    if "3" in which:
        # n=3 full is 1.9M graphs; restrict to repair-surviving loop profiles (the
        # impossibility-relevant subspace) to stay tractable.
        survs[3] = run(3, repair_only=True)
    print("\n" + "=" * 64)
    print("SUMMARY new-mechanism (repair-surviving) counterexamples:",
          {k: len(v) for k, v in survs.items()})
    print("=" * 64)
