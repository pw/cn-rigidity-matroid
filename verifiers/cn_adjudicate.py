#!/usr/bin/env python3
"""
cn_adjudicate.py  --  combine Engine A (exact orbit-matrix rank) + Engine B
(gain-sparsity counts) to adjudicate a candidate C_k gain graph returned by the
Pro reasoner.

GENUINE COUNTEREXAMPLE  <=>  the candidate PASSES all Theorem 7.6 gain counts
(the combinatorial characterization predicts RIGID) yet some irrep block rho_j,
2<=j<=k-2, is actually rank-deficient (FLEXIBLE).  We also report bipartiteness:
the known La Porta-Schulze family is bipartite, so a non-bipartite genuine
counterexample is the open target.

Free-vertex-only candidates fully supported.  Candidates using the central fixed
vertex are flagged (fixed-vertex column block M_{v0}^j is a pending Engine-A
extension) rather than silently mis-adjudicated.
"""
import sympy as sp
from cn_orbit_lab import orbit_matrix, rho_j_isostatic_target
from cn_gain_sparsity import passes_thm76, gain_order, is_balanced, zkj_matroid_rank

def _generic_rank(M):
    """Generic (max) rank over C via independent exact-rational samples of the
    symbolic config; roots of unity stay exact."""
    syms = sorted(M.free_symbols, key=lambda s: s.name)
    if not syms:
        return sp.simplify(M).rank()
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    best = 0
    for trial in range(6):
        sub = {s: sp.Rational(primes[(i + 3 * trial) % len(primes)]) for i, s in enumerate(syms)}
        best = max(best, sp.simplify(M.subs(sub)).rank())
    return best

def cover_is_bipartite(edges, free, k, fixed=None):
    """Build the actual cover graph G~ and BFS-2-color it (rigorous; no affine-coloring
    assumption).  Cover vertices: (v,t) for free v, t in Z_k; single 'C' for the centre.
    Edge (u,v,g) lifts to {(u,t),(v,t+g)} for all t (loops included)."""
    from collections import deque, defaultdict
    fixed = set(fixed or [])
    def node(v, t):
        return ('C',) if v in fixed else (v, t % k)
    adj = defaultdict(set)
    for (u, v, g) in edges:
        for t in range(k):
            nu, nv = node(u, t), node(v, t + g)
            if nu == nv:
                return False  # genuine self-loop in cover => odd
            adj[nu].add(nv); adj[nv].add(nu)
    color = {}
    for start in list(adj.keys()):
        if start in color:
            continue
        color[start] = 0
        dq = deque([start])
        while dq:
            x = dq.popleft()
            for y in adj[x]:
                if y not in color:
                    color[y] = color[x] ^ 1
                    dq.append(y)
                elif color[y] == color[x]:
                    return False
    return True

def adjudicate(k, edges, free, fixed=None, label=""):
    fixed = set(fixed or [])
    print("=" * 64)
    print(f"ADJUDICATE  {label}  (k={k})")
    print(f"  free={free}  fixed={sorted(fixed)}  edges={edges}")
    print("=" * 64)
    # Engine B: does the count predict RIGID?
    count_rigid = passes_thm76(edges, fixed, k, verbose=True)
    print(f"  Engine B -> passes Theorem 7.6 (count predicts RIGID): {count_rigid}")
    bip = cover_is_bipartite(edges, free, k, fixed)
    print(f"  cover bipartite: {bip}  ({'KNOWN family' if bip else 'NON-BIPARTITE (the open target)'})")

    if fixed:
        print("  [!] candidate uses the central fixed vertex -- Engine-A fixed-vertex")
        print("      block (M_v0^j) not yet implemented; rank verdict SKIPPED. Extend Engine A.")
        return {"count_rigid": count_rigid, "bipartite": bip, "rank_done": False}

    # Engine A: exact rank per irrep block, compared to the COUNT-PREDICTED rank P_j
    # (Z_k^j matroid rank), NOT 2|V| -- S^0/balanced gain groups carry inherited trivial
    # motions that legitimately lower the rigid target.  Counterexample <=> A_j < P_j.
    p = {v: sp.Matrix(list(sp.symbols(f"x_{v} y_{v}", real=True))) for v in free}
    flexible_blocks = []
    for j in range(2, k - 1):
        M = orbit_matrix(k, edges, free, p, j)
        r = _generic_rank(M)
        P = zkj_matroid_rank(edges, fixed, k, j)   # count-predicted rank
        flex = r < P                                # true insufficiency: actual below count
        if flex:
            flexible_blocks.append((j, r, P))
        print(f"  Engine A rho_{j}: actual rank {r} / count-predicted {P}  {'FLEXIBLE (A<P)' if flex else 'agrees (A=P)'}")
    actually_rigid = (len(flexible_blocks) == 0)

    genuine = count_rigid and not actually_rigid
    print("-" * 64)
    if genuine:
        js = ", ".join(f"rho_{j} (rank {r}<{t})" for j, r, t in flexible_blocks)
        novel = "NON-BIPARTITE => NOVEL OPEN-QUESTION HIT" if not bip else "bipartite => known LP-S family"
        print(f"  VERDICT: GENUINE COUNTEREXAMPLE at {js}.  {novel}")
    elif count_rigid and actually_rigid:
        print("  VERDICT: count rigid AND actually rigid -> agreement, NOT a counterexample.")
    else:
        print("  VERDICT: count does NOT predict rigid (under-braced / fails Thm 7.6) -> not a valid counterexample.")
    return {"count_rigid": count_rigid, "actually_rigid": actually_rigid,
            "flexible_blocks": flexible_blocks, "bipartite": bip, "genuine": genuine}

if __name__ == '__main__':
    # validate the pipeline on the known Fig 7(a) counterexample
    r = adjudicate(8, [('v', 'v', 1), ('v', 'v', 3)], ['v'], label="Fig 7(a) known bipartite")
    assert r["genuine"] and r["bipartite"], "pipeline should flag Fig7a genuine+bipartite"
    print("\nPipeline validated on Fig 7(a): genuine counterexample, bipartite (known).")
    print("Ready to adjudicate Pro's NON-bipartite candidates.")
