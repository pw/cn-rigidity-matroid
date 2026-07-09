#!/usr/bin/env python3
"""
cn_gain_sparsity.py  --  Engine B: exact gain-sparsity oracle for cyclic C_k.

Decides whether a quotient gain graph (G,psi) passes the gain-count conditions of
La Porta-Schulze Thm 7.6 (the count that the even-k>=8 counterexamples satisfy
WHILE being flexible).  Implements Def 3.7-3.8 + the S(k,j)/balanced/near-balanced
machinery of section 3.1, arXiv:2410.07931.

Gain graph: vertices (free + at most one fixed `v0`), edges (u,v,g) with g in Z_k;
loop iff u==v.  Reversing an edge negates its gain (mod k).

Counts (Def 3.7-3.8):
  (2,m,l)-sparse: |E(H)| <= 2|V(H)| + m|V0(H)| - l  for all subgraphs H, E(H)!=0.
  (2,m,3,l)-gain-sparse: (2,m,l)-sparse AND every balanced subgraph is (2,3)-sparse.
  Z_k^j (2<=j<=k-2): |E(H)| <= f_k^j(E(H)),  f_k^j(F)=sum_{X comp} (2|V(X)|-3+alpha(X)).
  alpha (per connected comp X): 0 balanced / 1 (j odd & <X>=Z2) / 2-|V0| S^{+-1} /
    2-2|V0| (S^0 or (V0=0 & proper near-balanced)) / 3-2|V0| otherwise.
  Thm 7.6 (lifting infinitesimally rigid): has a (2,0,3,1)-gain-tight spanning subgraph
    AND a (2,1,3,1)-gain-tight spanning subgraph AND a Z_k^j-gain-tight spanning subgraph
    for every 2<=j<=k-2.

Small-graph oracle: subgraph predicates by brute-force subset enumeration (candidates
are small).  near-balanced via switching search.  Matroid rank by greedy independence
(these counts are matroidal for the relevant k -- LP-S Remark 3.9).
"""
from math import gcd
from itertools import combinations

# ---------- gain group of a connected component ----------
def _cycle_gains(edges, fixed, k):
    """Gains of closed walks with NO fixed vertex => cycles in the free subgraph.
    Returns generator gcd d (subgroup <d> of Z_k); order n = k//d, balanced iff n==1."""
    free_edges = [(u, v, g) for (u, v, g) in edges if u not in fixed and v not in fixed]
    parent, pot = {}, {}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    verts = set()
    for (u, v, g) in free_edges:
        verts.add(u); verts.add(v)
    for x in verts:
        parent[x] = x; pot[x] = 0  # potential to root (additive, mod k)
    G = k
    for (u, v, g) in free_edges:
        if u == v:                      # free loop = closed walk of gain g
            G = gcd(G, g % k); continue
        ru, rv = find(u), find(v)
        if ru != rv:
            # union; set pot so that edge becomes consistent: pot[u] + g == pot[v]  (u->v gain g)
            # reattach rv-tree under ru: shift = (pot[u] + g) - pot[v]
            shift = (pot[u] + g - pot[v]) % k
            for x in list(parent):
                if find(x) == rv:
                    pot[x] = (pot[x] + shift) % k
            parent[rv] = ru
        else:
            cyc = (pot[u] + g - pot[v]) % k   # fundamental cycle gain
            G = gcd(G, cyc)
    d = gcd(G, k)
    n = k // d if d != 0 else 1
    return n  # order of <X>; 1 == balanced

def gain_order(edges, fixed, k):
    return _cycle_gains(edges, fixed, k)

def is_balanced(edges, fixed, k):
    return gain_order(edges, fixed, k) == 1

# ---------- S(k,j) classification ----------
def _S_set(k, j, i):
    out = []
    for n in range(2, k + 1):
        if k % n != 0:
            continue
        if (j % 2 == 1) and n == 2:   # j odd: n != 2
            continue
        if (j - i) % n == 0:
            out.append(n)
    return out

def is_S0(edges, fixed, k, j):
    n = gain_order(edges, fixed, k)
    return n >= 2 and n in _S_set(k, j, 0)

def is_Spm1(edges, fixed, k, j):
    n = gain_order(edges, fixed, k)
    return n >= 2 and (n in _S_set(k, j, 1) or n in _S_set(k, j, -1))

# ---------- near-balanced (switching search; V0 empty components) ----------
def _verts_of(edges):
    s = set()
    for (u, v, g) in edges:
        s.add(u); s.add(v)
    return s

def proper_near_balanced(edges, fixed, k):
    """V0=empty connected component. PNB iff unbalanced, <X> not Z2/Z3, and exists base
    vertex v + delta with an equivalent gain fn s.t. all v-incident edges have gain in
    {0,delta} (oriented to v) and all non-v edges have gain 0."""
    if any(u in fixed or v in fixed for (u, v, g) in edges):
        return False
    n = gain_order(edges, fixed, k)
    if n == 1 or n in (2, 3):
        return False
    V = _verts_of(edges)
    for base in V:
        non_v = [(u, v, g) for (u, v, g) in edges if u != base and v != base]
        # non-v edges must be switchable to all-id => balanced; switch potentials t on V\{base}
        if not is_balanced(non_v, fixed, k):
            continue
        # build potentials making non_v all-id (per connected piece); base pot = 0
        pot = {x: 0 for x in V}
        parent = {x: x for x in V}
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]; x = parent[x]
            return x
        ok_tree = True
        for (u, v, g) in non_v:
            if u == v:
                if g % k != 0:
                    ok_tree = False; break
                continue
            ru, rv = find(u), find(v)
            if ru != rv:
                shift = (pot[u] + g - pot[v]) % k
                for x in V:
                    if find(x) == rv:
                        pot[x] = (pot[x] + shift) % k
                parent[rv] = ru
        if not ok_tree:
            continue
        # residual gains on base-incident edges. A base-vertex SWITCH by s leaves LOOP
        # residuals invariant and shifts every non-loop base residual by -s. Sweep s --
        # the fix for the base-shift bug (the old code fixed pot[base]=0 and missed cores
        # like the affine-transfer hub whose residuals {1,2} only become {0,delta} after a
        # base shift). Audit 2026-06-18: this does NOT change any published-counterexample
        # count verdict; it only widens PNB detection to base-shifted cores.
        loop_res, nonloop_res = set(), set()
        for (u, v, g) in edges:
            if u != base and v != base:
                continue
            if u == base and v == base:        # loop at base (switch-invariant)
                loop_res.add(g % k)
            elif v == base:                    # u->base
                nonloop_res.add((g + pot[u]) % k)
            else:                              # base->v, oriented to base
                nonloop_res.add((pot[v] - g) % k)
        found = False
        for s in range(k):
            # non-loop base edges, oriented TO base, must share a SINGLE delta ({0,delta});
            # only LOOPS get the orientation ambiguity ({0,+-delta}). Using {0,+-delta} for
            # non-loops too was over-permissive -> false PNB on two-lobe graphs like D'
            # (residuals {1,2}), deflating P below A (A<=P violated). [fix 2026-06-19]
            nl_nz = {(r - s) % k for r in nonloop_res} - {0}
            lp_nz = {r % k for r in loop_res} - {0}
            if not (nl_nz or lp_nz):
                continue   # balanced via this base/shift, not unbalanced-with-delta
            for delta in range(1, k):
                if nl_nz <= {delta % k} and lp_nz <= {delta % k, (k - delta) % k}:
                    found = True; break
            if found:
                break
        if found:
            return True
    return False

# ---------- alpha and f_k^j ----------
def alpha(edges, fixed, k, j):
    """alpha_k^j for a CONNECTED component given by `edges`."""
    V0 = len([x for x in _verts_of(edges) if x in fixed])
    if is_balanced(edges, fixed, k):
        return 0
    n = gain_order(edges, fixed, k)
    if (j % 2 == 1) and n == 2:
        return 1
    if is_Spm1(edges, fixed, k, j):
        return 2 - V0
    if is_S0(edges, fixed, k, j) or (V0 == 0 and proper_near_balanced(edges, fixed, k)):
        return 2 - 2 * V0
    return 3 - 2 * V0

def _components(edges):
    """Connected components of an edge set -> list of edge-lists."""
    parent = {}
    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for (u, v, g) in edges:
        find(u); find(v); parent[find(u)] = find(v)
    comp = {}
    for (u, v, g) in edges:
        comp.setdefault(find(u), []).append((u, v, g))
    return list(comp.values())

def f_kj(edges, fixed, k, j):
    total = 0
    for X in _components(edges):
        Vx = len(_verts_of(X))
        total += 2 * Vx - 3 + alpha(X, fixed, k, j)
    return total

# ---------- sparsity / tightness predicates (brute force over subgraphs) ----------
def _subgraphs(edges):
    for r in range(1, len(edges) + 1):
        for sub in combinations(edges, r):
            yield list(sub)

def is_2ml_sparse(edges, fixed, k, m, l):
    for H in _subgraphs(edges):
        Vh = _verts_of(H); V0h = len([x for x in Vh if x in fixed])
        if len(H) > 2 * len(Vh) + m * V0h - l:
            return False
    return True

def is_2m3l_gain_sparse(edges, fixed, k, m, l):
    if not is_2ml_sparse(edges, fixed, k, m, l):
        return False
    for H in _subgraphs(edges):
        if is_balanced(H, fixed, k):
            Vh = _verts_of(H)
            if len(H) > 2 * len(Vh) - 3:   # balanced subgraph must be (2,3)-sparse
                return False
    return True

def is_2m3l_gain_tight(edges, fixed, k, m, l):
    if not is_2m3l_gain_sparse(edges, fixed, k, m, l):
        return False
    V = _verts_of(edges); V0 = len([x for x in V if x in fixed])
    return len(edges) == 2 * len(V) + m * V0 - l

def is_Zkj_gain_sparse(edges, fixed, k, j):
    for H in _subgraphs(edges):
        if len(H) > f_kj(H, fixed, k, j):
            return False
    return True

def is_Zkj_gain_tight(edges, fixed, k, j):
    return is_Zkj_gain_sparse(edges, fixed, k, j) and len(edges) == f_kj(edges, fixed, k, j)

def zkj_matroid_rank(edges, fixed, k, j):
    """COUNT-PREDICTED rank of the rho_j orbit matrix = rank of the Z_k^j gain-sparsity
    matroid on E (max gain-sparse subset).  By Prop 3.10 this is an UPPER BOUND on the
    true orbit-matrix rank; equality holds for k=4,6,odd.  For even k>=8, true rank <
    this value IS the counterexample (the count over-predicts rigidity).  This is the
    correct rigidity target per block -- NOT 2|V|, because S^0/balanced gain groups carry
    inherited (legitimate) trivial motions that reduce the achievable rank."""
    return _matroid_rank(edges, fixed, k, lambda E, f, kk: is_Zkj_gain_sparse(E, f, kk, j))[0]

# ---------- matroid rank (greedy) + spanning-tight existence ----------
def _matroid_rank(edges, fixed, k, indep_pred):
    basis = []
    for e in edges:
        if indep_pred(basis + [e], fixed, k):
            basis.append(e)
    return len(basis), basis

def has_tight_spanning(edges, fixed, k, kind, j=None):
    """Does (G,psi) contain a [kind]-gain-tight spanning subgraph?  kind in
    {'2031','2131','Zkj'}.  True iff matroid rank == tight target on full V."""
    V = _verts_of(edges); V0 = len([x for x in V if x in fixed])
    if kind == '2031':
        pred = lambda E, f, kk: is_2m3l_gain_sparse(E, f, kk, 0, 1)
        target = 2 * len(V) + 0 * V0 - 1
    elif kind == '2131':
        pred = lambda E, f, kk: is_2m3l_gain_sparse(E, f, kk, 1, 1)
        target = 2 * len(V) + 1 * V0 - 1
    elif kind == 'Zkj':
        pred = lambda E, f, kk: is_Zkj_gain_sparse(E, f, kk, j)
        target = f_kj(edges, fixed, k, j)  # tight target for the full spanning structure
    rank, _ = _matroid_rank(edges, fixed, k, pred)
    return rank >= target, rank, target

def passes_thm76(edges, fixed, k, verbose=False):
    """Does (G,psi) satisfy all of Theorem 7.6 (count predicts the lifting RIGID)?"""
    ok0, r0, t0 = has_tight_spanning(edges, fixed, k, '2031')
    ok1, r1, t1 = has_tight_spanning(edges, fixed, k, '2131')
    if verbose:
        print(f"    rho_0  (2,0,3,1): rank {r0}/{t0}  {'OK' if ok0 else 'FAIL'}")
        print(f"    rho_1  (2,1,3,1): rank {r1}/{t1}  {'OK' if ok1 else 'FAIL'}")
    allj = ok0 and ok1
    for j in range(2, k - 1):
        okj, rj, tj = has_tight_spanning(edges, fixed, k, 'Zkj', j=j)
        if verbose:
            print(f"    rho_{j} Z_{k}^{j}:   rank {rj}/{tj}  {'OK' if okj else 'FAIL'}")
        allj = allj and okj
    return allj

# ================= validation suite =================
def _suite():
    ok_all = True
    print("=" * 64)
    print("ENGINE B VALIDATION")
    print("=" * 64)

    # CONTROL 1 -- Fig 7(a): k=8, 1 free vertex v, loops gain 1 and 3.  Must PASS Thm 7.6.
    print("\n[1] Fig 7(a) control (k=8, loops 1 & 3) -- expect PASSES Thm 7.6:")
    E = [('v', 'v', 1), ('v', 'v', 3)]
    p76 = passes_thm76(E, set(), 8, verbose=True)
    z4 = is_Zkj_gain_tight(E, set(), 8, 4)
    print(f"    -> passes Thm 7.6: {p76}; Z_8^4-gain-tight (whole): {z4}")
    ok_all &= (p76 and z4)

    # NEGATIVE control -- add a 3rd loop (gain 5): over-dense, must FAIL sparsity.
    print("\n[2] Negative (3 loops 1,3,5) -- expect FAILS (over-dense):")
    E2 = [('v', 'v', 1), ('v', 'v', 3), ('v', 'v', 5)]
    z4n = is_Zkj_gain_sparse(E2, set(), 8, 4)
    print(f"    -> Z_8^4-gain-sparse: {z4n} (expect False)")
    ok_all &= (not z4n)

    # S^0(9,3) -- Example 3.5: k=9,j=3; u free + v0 fixed; loop at u gain 3, edge (u,v0) id.
    print("\n[3] Example 3.5  S^0(9,3): loop u gain 3 + edge u-v0 -- expect <X>=Z3, S^0, alpha=0:")
    E3 = [('u', 'u', 3), ('u', 'v0', 0)]
    n3 = gain_order(E3, {'v0'}, 9)
    s0 = is_S0(E3, {'v0'}, 9, 3)
    a3 = alpha(E3, {'v0'}, 9, 3)
    print(f"    -> order <X>={n3} (expect 3); is_S0={s0} (expect True); alpha={a3} (expect 0)")
    ok_all &= (n3 == 3 and s0 and a3 == 0)

    # proper near-balanced -- constructed: parallel edges w->v gains 0 and 2 (k=8). delta=2.
    print("\n[4] Proper near-balanced (k=8, parallel w->v gains 0,2) -- expect PNB True, <X>=Z4:")
    E4 = [('w', 'v', 0), ('w', 'v', 2)]
    n4 = gain_order(E4, set(), 8)
    pnb = proper_near_balanced(E4, set(), 8)
    print(f"    -> order={n4} (expect 4); proper_near_balanced={pnb} (expect True)")
    ok_all &= (n4 == 4 and pnb)

    print("\n" + "=" * 64)
    print("ENGINE B:", "VALIDATED" if ok_all else "CHECK FAILED")
    print("=" * 64)
    return ok_all

if __name__ == '__main__':
    _suite()
