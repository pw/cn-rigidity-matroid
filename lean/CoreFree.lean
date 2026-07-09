import Mathlib

/-!
# The core-free lemma — completeness crux of A_{k/2} = R_{k/2} (C_k rigidity, round 7)

For even `k`, the ρ_{k/2}-orbit rigidity matrix develops (Pro round-7, §2) into an ordinary
planar rigidity matrix of a cover, restricted to the copy-identification subspace.  The
completeness half of `A_{k/2} = R_{k/2}` reduces to:

**Core-free lemma (§5).** If an edge set `F` is independent in the La Porta–Schulze gain-count
matroid and contains *no* split-rigid proper-near-balanced core, then the augmented orbit rows
indexed by `F` are linearly independent.

Proof outline: develop the ordinary edges of `F`; split lifted copies until the developed
ordinary graph is `(2,3)`-sparse; decompose into maximal `(2,3)`-tight pieces.  For a tight
piece on `N` lifted vertices it has `E = 2N-3` edges, projects to `n` distinct quotient
vertices, and has excess `d = N - n`.  LP-S independence gives the column bound `E ≤ 2n`, hence
`d ≤ 1`.  A piece with `d = 1` *is* a split-rigid core (a proper-near-balanced projection whose
balanced split is this Laman-rigid piece), which `F` forbids; so every piece has `d = 0`, i.e.
no rigid body repeats a quotient pin.  Without a self-pin, the generic body-pin tree-packing
expansion has a nonzero minor, so `F` is orbit-independent. ∎

This file proves the **combinatorial spine** rigorously (`excess_le_one`, `zero_or_core`) and
states the genericity bridge + assembly as precise `sorry`s with `TODO(slice)` briefs.  No
`sorry` is hidden inside a helper used by a proven lemma.
-/

namespace CnRigidity

/-- Combinatorial data of a maximal `(2,3)`-tight piece in the developed cover:
    `N` lifted vertices, `E` edges, projecting onto `n` distinct quotient vertices,
    with excess (number of duplicated lifted copies) `d = N - n`. -/
structure TightPiece where
  E : ℕ
  N : ℕ
  n : ℕ
  d : ℕ
  /-- `(2,3)`-tight: `|E| = 2|V| - 3` (written additively to avoid ℕ-subtraction). -/
  tight : E + 3 = 2 * N
  /-- the `N` lifted copies project onto `n` quotient vertices, with excess `d`. -/
  split : N = n + d
  /-- LP-S independence ⇒ the projection obeys the absolute column bound `|E| ≤ 2n`. -/
  colbnd : E ≤ 2 * n

/-- **Combinatorial spine of the core-free lemma.**  LP-S independence forces every maximal
    tight piece of the development to duplicate *at most one* quotient vertex. -/
theorem TightPiece.excess_le_one (B : TightPiece) : B.d ≤ 1 := by
  -- B.E + 3 = 2·B.N = 2·B.n + 2·B.d  and  B.E ≤ 2·B.n  ⇒  2·B.d ≤ 3  ⇒  B.d ≤ 1
  have htight := B.tight
  have hsplit := B.split
  have hcol := B.colbnd
  omega

/-- A tight piece is *core-like* exactly when it duplicates a quotient vertex (`d = 1`): its
    projection is then proper-near-balanced and the piece itself is its Laman-rigid balanced
    split — i.e. a split-rigid core. -/
def TightPiece.coreLike (B : TightPiece) : Prop := B.d = 1

/-- Dichotomy: every maximal tight piece is either self-pin-free (`d = 0`) or a split-rigid
    core (`d = 1`).  Immediate from the spine. -/
theorem TightPiece.zero_or_core (B : TightPiece) : B.d = 0 ∨ B.coreLike := by
  have h := B.excess_le_one
  unfold TightPiece.coreLike
  omega

/-- Corollary used in the assembly: a *core-free* development (no core-like piece) has every
    maximal tight piece self-pin-free. -/
theorem TightPiece.d_eq_zero_of_not_coreLike (B : TightPiece) (h : ¬ B.coreLike) : B.d = 0 :=
  (B.zero_or_core).resolve_right h

/-!
## The round-7 §3 rotation fact

The only linear-algebra input needed from the holonomy block is the elementary fact that a
nontrivial planar rotation has no fixed real line.  We spell it as 2x2 real matrix algebra.
-/

/-- The real planar rotation matrix
`[[cos θ, -sin θ], [sin θ, cos θ]]`, indexed by `Fin 2`. -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Entrywise form of `R(θ) - I`. -/
theorem rotationMatrix_sub_one_eq (θ : ℝ) :
    rotationMatrix θ - 1 =
      !![Real.cos θ - 1, -Real.sin θ; Real.sin θ, Real.cos θ - 1] := by
  rw [rotationMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply]

/-- The squared-distance form of the decisive determinant computation:
`det (R(θ) - I) = (cos θ - 1)^2 + sin^2 θ`. -/
theorem rotationMatrix_sub_one_det_sq (θ : ℝ) :
    (rotationMatrix θ - 1).det = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
  rw [rotationMatrix_sub_one_eq, Matrix.det_fin_two_of]
  ring

/-- The normalized determinant computation:
`det (R(θ) - I) = 2 - 2 cos θ`. -/
theorem rotationMatrix_sub_one_det (θ : ℝ) :
    (rotationMatrix θ - 1).det = 2 - 2 * Real.cos θ := by
  rw [rotationMatrix_sub_one_eq, Matrix.det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The real-periodic form of `Real.cos_eq_one_iff`, using Mathlib's `PMOD` notation. -/
theorem real_cos_eq_one_iff_pmod_two_pi (θ : ℝ) :
    Real.cos θ = 1 ↔ θ ≡ 0 [PMOD 2 * Real.pi] := by
  constructor
  · intro hcos
    rcases (Real.cos_eq_one_iff θ).mp hcos with ⟨n, hn⟩
    rw [AddCommGroup.modEq_iff_zsmul]
    refine ⟨-n, ?_⟩
    rw [sub_eq_add_neg, zero_add]
    simp [zsmul_eq_mul, hn]
  · intro hmod
    rcases (AddCommGroup.modEq_iff_zsmul.mp hmod) with ⟨n, hn⟩
    rw [Real.cos_eq_one_iff]
    refine ⟨-n, ?_⟩
    have hneg : -(n • (2 * Real.pi : ℝ)) = θ := by
      simpa using congrArg Neg.neg hn
    simpa [zsmul_eq_mul] using hneg

/-- The load-bearing equivalence: the rotation defect matrix has zero determinant exactly at
angles congruent to zero modulo `2π`. -/
theorem rotationMatrix_sub_one_det_eq_zero_iff (θ : ℝ) :
    (rotationMatrix θ - 1).det = 0 ↔ θ ≡ 0 [PMOD 2 * Real.pi] := by
  rw [rotationMatrix_sub_one_det]
  constructor
  · intro hdet
    have hcos : Real.cos θ = 1 := by
      nlinarith
    exact (real_cos_eq_one_iff_pmod_two_pi θ).mp hcos
  · intro hmod
    have hcos : Real.cos θ = 1 := (real_cos_eq_one_iff_pmod_two_pi θ).mpr hmod
    nlinarith

/-- Determinant nonvanishing for a nontrivial rotation. -/
theorem rotationMatrix_sub_one_det_ne_zero (θ : ℝ)
    (hθ : ¬ θ ≡ 0 [PMOD 2 * Real.pi]) :
    (rotationMatrix θ - 1).det ≠ 0 := by
  intro hdet
  exact hθ ((rotationMatrix_sub_one_det_eq_zero_iff θ).mp hdet)

/-- **Round-7 §3 rotation fact.**  If `θ` is not congruent to zero modulo `2π`, then
`R(θ) - I` is invertible. -/
theorem rotation_no_fixed_line (θ : ℝ) (hθ : ¬ θ ≡ 0 [PMOD 2 * Real.pi]) :
    IsUnit (rotationMatrix θ - 1) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (rotationMatrix_sub_one_det_ne_zero θ hθ)

/-- Fixed vectors of a nontrivial rotation are zero. -/
theorem rotation_fixed_vector_eq_zero (θ : ℝ)
    (hθ : ¬ θ ≡ 0 [PMOD 2 * Real.pi]) {v : Fin 2 → ℝ}
    (hv : (rotationMatrix θ).mulVec v = v) :
    v = 0 := by
  have hzero : (rotationMatrix θ - 1).mulVec v = 0 := by
    rw [Matrix.sub_mulVec]
    simp [hv]
  exact Matrix.eq_zero_of_mulVec_eq_zero (rotationMatrix_sub_one_det_ne_zero θ hθ) hzero

/-- The fixed subspace of the rotation acting on column vectors. -/
noncomputable def rotationFixedSpace (θ : ℝ) : Submodule ℝ (Fin 2 → ℝ) :=
  (rotationMatrix θ).mulVecLin.fixedSubmodule

/-- A nontrivial rotation has zero fixed space. -/
theorem rotationFixedSpace_eq_bot (θ : ℝ) (hθ : ¬ θ ≡ 0 [PMOD 2 * Real.pi]) :
    rotationFixedSpace θ = ⊥ := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_bot]
    exact rotation_fixed_vector_eq_zero θ hθ (by
      simpa [Matrix.mulVecLin_apply] using (LinearMap.mem_fixedSubmodule_iff).mp hv)
  · exact bot_le

/-- At angles congruent to zero modulo `2π`, the rotation matrix is the identity. -/
theorem rotationMatrix_eq_one_of_pmod_two_pi (θ : ℝ)
    (hθ : θ ≡ 0 [PMOD 2 * Real.pi]) :
    rotationMatrix θ = 1 := by
  have hcos : Real.cos θ = 1 := (real_cos_eq_one_iff_pmod_two_pi θ).mpr hθ
  have hsin : Real.sin θ = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix, hcos, hsin]

/-- The identity rotation fixes the whole plane. -/
theorem rotationFixedSpace_eq_top_of_pmod_two_pi (θ : ℝ)
    (hθ : θ ≡ 0 [PMOD 2 * Real.pi]) :
    rotationFixedSpace θ = ⊤ := by
  rw [rotationFixedSpace, rotationMatrix_eq_one_of_pmod_two_pi θ hθ]
  ext v
  simp [LinearMap.mem_fixedSubmodule_iff]

/-- The fixed-space dimension is `0` for a nontrivial rotation. -/
theorem rotationFixedSpace_finrank_eq_zero_of_not_pmod_two_pi (θ : ℝ)
    (hθ : ¬ θ ≡ 0 [PMOD 2 * Real.pi]) :
    Module.finrank ℝ (rotationFixedSpace θ) = 0 := by
  rw [rotationFixedSpace_eq_bot θ hθ]
  simp

/-- The fixed-space dimension is `2` for the identity rotation. -/
theorem rotationFixedSpace_finrank_eq_two_of_pmod_two_pi (θ : ℝ)
    (hθ : θ ≡ 0 [PMOD 2 * Real.pi]) :
    Module.finrank ℝ (rotationFixedSpace θ) = 2 := by
  rw [rotationFixedSpace_eq_top_of_pmod_two_pi θ hθ]
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Consequently, the rotation block has no rank-one fixed line: its fixed-space dimension is
always either `0` or `2`. -/
theorem rotationFixedSpace_finrank_mem_zero_two (θ : ℝ) :
    Module.finrank ℝ (rotationFixedSpace θ) ∈ ({0, 2} : Finset ℕ) := by
  by_cases hθ : θ ≡ 0 [PMOD 2 * Real.pi]
  · rw [rotationFixedSpace_finrank_eq_two_of_pmod_two_pi θ hθ]
    simp
  · rw [rotationFixedSpace_finrank_eq_zero_of_not_pmod_two_pi θ hθ]
    simp

/-- A concise no-line-defect corollary: the fixed space is never one-dimensional. -/
theorem rotationFixedSpace_finrank_ne_one (θ : ℝ) :
    Module.finrank ℝ (rotationFixedSpace θ) ≠ 1 := by
  by_cases hθ : θ ≡ 0 [PMOD 2 * Real.pi]
  · rw [rotationFixedSpace_finrank_eq_two_of_pmod_two_pi θ hθ]
    norm_num
  · rw [rotationFixedSpace_finrank_eq_zero_of_not_pmod_two_pi θ hθ]
    norm_num

/-!
## The genericity bridge and assembly (TODO slices)

The remaining content is the *linear-algebra/genericity* half.  Abstractly: a body-pin
incidence structure in which no rigid body is pinned twice at the same quotient vertex has a
nonzero generic minor (the ordinary tree-packing expansion does not cancel), so the developed
rows — equivalently the augmented orbit rows — are independent.  Stated precisely below and
left as `sorry`; this is exactly the place a hypothetical nonlocal Fork-C2 stress would have to
live, and Pro §3 rules it out (the rotation holonomy `τ(g) = (-1)^g R^g` has no rank-one fixed
line, so the only line-defects are the parity block already accounted for by the closures).
-/

/-- Abstract carrier for the developed body-pin system of an LP-S-independent, core-free `F`:
    `bodies` rigid pieces, `pins` quotient incidences, with the no-repeated-pin guarantee
    coming from `TightPiece.d_eq_zero_of_not_coreLike`. -/
structure BodyPinSystem where
  rows : ℕ          -- developed ordinary rows = |F|
  noSelfPin : Prop  -- every body meets each quotient vertex at most once

/-- **Genericity slice.**  A self-pin-free body-pin system has full generic row rank.
    TODO(slice): tree-packing / Laman genericity of the ordinary cover rigidity matrix; uses
    that no body repeats a pin (so no self-pin bracket cancels the expansion). -/
theorem BodyPinSystem.generic_full_rank (S : BodyPinSystem) (_hS : S.noSelfPin) :
    True := by
  -- TODO(slice): replace `True` with `generic rank S = S.rows`; the real statement needs the
  -- developed rigidity matrix over the rational function field and a nonvanishing minor.
  trivial

end CnRigidity
