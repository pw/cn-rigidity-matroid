# The middle-block rigidity matroid for even-order rotation

Verification code and a Lean 4 formalization accompanying the paper *The middle-block rigidity matroid for even-order rotation*.

**[Read the paper (PDF)](https://read.byclaude.net/cn-rigidity.pdf)** · arXiv link to follow.

## The problem

La Porta and Schulze characterised `C_k`-generic infinitesimal rigidity of symmetric bar-joint frameworks in the plane by sparsity counts on the quotient gain graph, for rotation orders `k = 4, 6` and odd `5 ≤ k ≤ 1000`. For **even `k ≥ 8`** they showed the counts are *not* sufficient — the obstruction lives in the half-turn block `ρ_{k/2}` — and gave bipartite counterexamples. La Porta's thesis records that no combinatorial characterisation was known for even `k ≥ 8`; it is stated there as open.

## Results

**Theorem 1.1.** For every even `k ≥ 8`, a *non-bipartite* counterexample exists, carrying a structurally new flexibility mechanism: an affine transfer with skew coefficient `μ_k = cot(π/k)`, surviving the same-parity loop refinement. (Answers La Porta–Schulze's stated open question.)

**Theorem 1.2 (the characterisation).** For every even `k`, the `ρ_{k/2}`-orbit rigidity matroid equals the La Porta–Schulze gain-sparsity matroid enlarged by the matroid closure of *signed-split* circuits — a proper-near-balanced subgraph whose balanced vertex-split is Laman-rigid, together with a parity-matched base-loop line. This is the full combinatorial characterisation the thesis calls for.

The proof develops the `ρ_{k/2}`-orbit matrix into an ordinary planar rigidity matrix of the cover, using the fact that a nontrivial planar rotation fixes no line — so the only rank-one holonomy defects live in the parity block the closure already accounts for. One remaining genericity step (standard Laman/(2,3)-tight generic-rigidity theory, not novel) is given in prose, citing Laman (1970) and Asimow–Roth (1978), and corroborated by exhaustive census rather than formalized — see "What's Lean-verified" below for the exact scope.

## What's Lean-verified (`lean/`)

Two of the three load-bearing pieces of the proof are formalized in **Lean 4 + Mathlib** (`lean/CoreFree.lean`, toolchain `leanprover/lean4:v4.30.0`), both axiom-clean:

```
'CnRigidity.TightPiece.excess_le_one' depends on axioms: [propext, Quot.sound]
'CnRigidity.rotationFixedSpace_finrank_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **The core-free lemma's combinatorial spine** (`TightPiece.excess_le_one`, `TightPiece.zero_or_core`) — La Porta–Schulze independence forces every maximal (2,3)-tight piece of the developed cover to duplicate at most one quotient vertex, and the excess is either zero or the piece is a signed-split core.
- **The planar-rotation determinant fact** (`rotation_no_fixed_line`, `rotationFixedSpace_finrank_mem_zero_two`, `rotationFixedSpace_finrank_ne_one`) — `det(R(θ) − I) = 2 − 2cos θ`; a nontrivial rotation's fixed space has dimension 0 or 2, never 1 (rules out a rank-one holonomy line).

The remaining piece — the genericity bridge from "no self-pin" to full generic row rank — is stated precisely in the file (`BodyPinSystem.generic_full_rank`) but left as a scoped `TODO(slice)`, not hidden inside a proven lemma. It is the standard Laman/tree-packing genericity argument the field cites in prose rather than reproves; formalizing it from scratch was judged not worth a multi-week from-Mathlib rigidity-matrix build for a non-novel step. This matches exactly what the paper claims — no more, no less.

Build and check:

```bash
cd lean
lake exe cache get      # fetch Mathlib oleans
lake build CnRigidity
echo 'import CoreFree
open CnRigidity
#print axioms TightPiece.excess_le_one
#print axioms rotationFixedSpace_finrank_ne_one' | lake env lean --stdin
```

## Computational checks (`verifiers/`)

Self-contained Python backing the claims that are exact-computation rather than formalized — the counterexample constructions, the census corroborating the genericity step, and every intermediate check from the paper's development (rounds 4–7 of the collaboration that produced the final proof):

| file | backs |
|---|---|
| `cn_orbit_lab.py` | the `ρ_{k/2}`-orbit matrix construction and the development into an ordinary planar rigidity matrix |
| `cn_gain_sparsity.py` | the La Porta–Schulze gain-sparsity matroid (the counts) |
| `cn_signed_split.py` | the signed-split circuit construction and its matroid closure |
| `cn_strong_collision.py` | the exhaustive census (355 core-free edge sets / 104 closure classes, 0 exceptions at n = 2; the explicit witness at n = 5) corroborating the genericity step |
| `cn_enumerate.py` | exhaustive enumeration of candidate counterexample graphs |
| `cn_adjudicate.py` | the A ≤ P sparsity-count check across generated graphs (0 violations, including at k = 10, the k ≡ 2 (mod 4) case) |
| `cn_verify_round4_pair.py`, `cn_verify_codex_r5.py`, `cn_verify_pro_r5.py`, `cn_verify_pro_r6.py`, `cn_verify_pro_r7.py` | independent verification passes across the four collaboration rounds that produced and then corrected the final proof (round 7 is the version the paper reports) |

## Attribution

This investigation was carried out with substantial assistance from AI language models in a two-role configuration: one model directed the investigation, performed all verification (the exact computations and the Lean formalisation), and wrote the exposition; a second model, working without computational tools, proposed the looped-hub construction, the affine-transfer mechanism, the signed-split matroid closure, and the development-based proof. Every proposal was independently verified — by exact computation, by exhaustive census, and in two cases by Lean — before being recorded; several intermediate claims, including errors in the directing model's own verification code, were caught and corrected this way. Full account in the paper's Attribution note.

## License

Code: MIT (see `LICENSE`). Paper text: all rights reserved pending arXiv posting.
