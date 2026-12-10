import Qatlib.Concepts.FiniteLocc.LOCCProgram.Entanglement
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Module
/-!

# Werner three-copy reconstruction: bipartite Werner model scaffold

This module is the first bounded step of the research line for the
three-copy Werner reconstruction problem.  The problem statement
fixes the Werner parameterization `ρ_α = (I − α·F)/(d·(d−α))` on `Fin d × Fin d`
(second factor carrying the partial transpose) and requires, before any
three-copy certificate work, a mathematically legal Werner state together
with the representation bridges into the frozen library vocabulary.

What is proved here (no unproved placeholders, no new axioms):

* `swapMatrix_mul_swapMatrix`: the flip operator `F` is an involution (`F² = 1`),
  and `trace_swapMatrix` computes its trace as `d`;
* `werner_state_density`: for `2 ≤ d` and `0 ≤ α ≤ 1` the Werner state
  `ρ_α` is positive semidefinite with trace one, mirroring the frozen
  `IsDensityOperator` shape on the bipartite index type `Fin d × Fin d`;
* `partialTranspose_swapMatrix`: the second-factor partial transpose of the
  flip operator is exactly the frozen maximally-entangled matrix `omegaMatrix`
  (i.e. `F^Γ = |Ω⟩⟨Ω|`), the problem's omega/partial-transpose bridge;
* `werner_partialTranspose`: the partial transpose of `ρ_α` in the frozen
  `omegaMatrix` vocabulary;
* `werner_npt_iff`: the NPT threshold theorem — within the legal state range
  `0 ≤ α ≤ 1`, `d ≥ 2`, the partial transpose of `ρ_α` fails to be positive
  semidefinite **iff** `1/d < α`.  This is the entry certificate needed by the
  sibling questions (one of them requires NPT instances in
  `1/d < α ≤ 37/80`).

Direct calls into the pinned sources of the frozen statements:

* `Qatlib.Concepts.FiniteLocc.LOCCProgram.partialTranspose_apply`
  and `partialTranspose_smul` from
  `Qatlib/Concepts/FiniteLocc/LOCCProgram/Entanglement.lean`;
* `Qatlib.Concepts.ChannelTheory.Stinespring.omegaMatrix` and
  `omegaMatrix_posSemidef` from
  `Qatlib/Concepts/ChannelTheory/Stinespring/ChannelStructureKraus.lean`
  (the latter is consumed directly in `werner_ppt_of_le`).

Honest residuals (not claimed here): the three-copy quadratic form
`q_α(C) = Σ_S (−α)^|S| ‖Tr_S C‖_F²`, its `d = 3` sharp value `(1−2α)(1−α)²`,
minimizer classification, certificate soundness, and the
`Fin d × Fin d ≃ Fin (d*d)` reindexing bridge from the bipartite density pair
to the frozen `IsDensityOperator` (a statement on `Operator D`) remain open on
this line; see the research notes.

## Second step (three-copy quadratic form, first block)

This module now carries the definition and first block of the problem's
three-copy quadratic form `q_α(C) = Σ_{S ⊆ {1,2,3}} (−α)^|S| ‖Tr_S C‖_F²`
(no unproved placeholders, no new axioms):

* `frobSq` (Frobenius square as a summable complex sum, with
  `frobSq_nonneg`, `frobSq_smul`, `frobSq_one`) and the seven site partial
  traces `ptrace1/2/3`, `ptrace12/13/23`, `ptrace123` on the problem's
  `A₁A₂A₃ | B₁B₂B₃` index layout, with their scalar-rescaling lemmas;
* `qForm` — the quadratic form itself, expanded by subset cardinality exactly
  as in the problem statement — plus the structural lemmas `qForm_zero_alpha`
  (`q_0(C) = ‖C‖_F²`, the `S = ∅` term) and `qForm_smul`
  (quadratic homogeneity `q_α(c • C) = |c|² q_α(C)`);
* **first block (identity):** `qForm_one` computes `q_α(I) = d³(1 − αd)³` —
  the cube of the single-copy NPT witness value at the `d³` Frobenius scale —
  via the seven explicit partial traces of the identity;
* **first block (achiever):** `achieverC d a b` is the problem's endpoint
  achiever `C* = E₁₁ ⊗ E₁₁ ⊗ (E₁₁ + E₂₂)` in anchor form (value `1` exactly
  at the diagonal positions `(a,a,a)` and `(a,a,b)`, `a ≠ b`); the seven
  `ptrace*_achiever` lemmas compute its partial traces explicitly, and
  `frobSq_ptrace1/2/3/12/13/23_achiever` evaluate six of the seven Frobenius
  squares (`2, 2, 4, 2, 4, 4`) — the achiever-side of the sharp curve
  `(1−2α)(1−α)²` (fully verified by the exact-rational numerics in
  the diagnostic script); the remaining assembly
  (`frobSq (achieverC d a b) = 2` and the packaged value
  `q_α(C*) = 2(1−2α)(1−α)²`) is an honest residual of this round;
* **flat-index bridge (side line):** `posSemidef_reindex` and
  `trace_reindex` transport positive semidefiniteness and the trace through
  `Matrix.reindex` by an equivalence, and `werner_isDensityOperator_flat`
  lands the Werner state, after the `finProdFinEquiv :
  Fin d × Fin d ≃ Fin (d*d)` reindexing, in the frozen
  `IsDensityOperator` vocabulary on `Operator (d*d)` — closing the
  relabeling-bridge residual recorded in the first step.

Honest residuals of the second step: the `frobSq`/`qForm` achiever
assembly above, the `q_α(C) ≥ (1−2α)(1−α)²‖C‖_F²` lower bound over rank-≤2
operators (certificate work), the rank-2 certification of the achiever, and
the expectation bridge `q_α(C) = [d(d−α)]³⟨v_C|(ρ_α^Γ)^{⊗3}|v_C⟩` remain
open; see the research notes.

## Fourth block: rank-≤2 certificate chain, first bricks

The first bricks of the problem's lower-bound certificate chain (no unproved
placeholders, no new axioms):

* **single-site Cauchy–Schwarz** `absSq_trace_le_card`:
  `|tr c|² ≤ (#site)·‖c‖²_F`, proved as Cauchy–Schwarz in `EuclideanSpace ℂ`
  between the all-ones vector and the diagonal of `c` (identity-tight), with
  the d = 2 specialization `absSq_trace_le_two` for qubit sites;
* **single-site factor bound** `siteForm_ge`:
  `‖c‖²_F − α|tr c|² ≥ (1−αd)‖c‖²_F` for every `α ≥ 0` (no smallness needed
  at the factor level);
* **rank certification** `rank_achieverC`: the achiever `C*` is exactly rank
  two — it is the diagonal matrix with `1` at the two anchored diagonal
  positions, and `Matrix.rank_diagonal` counts them;
* **lower-bound assembly** `qForm_kron3_ge`: on product sites,
  `q_α(c₁⊗c₂⊗c₃) ≥ (1−αd)³∏ᵢ‖cᵢ‖²_F` under the hypothesis `αd ≤ 1` (the
  hypothesis is genuinely necessary — beyond it the product direction flips,
  as the exact-rational flip witness in
  the diagnostic script check 6 shows), with the
  d = 2 reading `qForm_kron3_ge_two` giving the clean `(1−2α)³` bound on the
  problem's parameter range `0 ≤ α ≤ 1/2`.

Honest residuals: the problem's full rank-≤2 bound
`q_α(C) ≥ (1−2α)(1−α)²‖C‖²_F` (needs the rank-≤2 *spectral* single-site
Cauchy–Schwarz `|tr c|² ≤ 2‖c‖²` and the separation of non-product
operators), the expectation bridge, and the `frobSq`/`SchattenTwo` bridge
remain open; see the research notes.

## Fifth block: spectral rank CS and the sharp mixed-factor assembly

The spectral core of the problem's sharp curve, assembled on the product
subfamily (no unproved placeholders, no new axioms):

* **spectral rank Cauchy–Schwarz** `absSq_trace_le_of_rank_le`: for a square
  complex site of rank at most `r`, `|tr c|² ≤ r·‖c‖²_F` — the rank-sensitive
  sharpening of `absSq_trace_le_card` (which pays the full ambient dimension).
  The chain runs `|tr c| ≤ ‖c‖_*` (`Matrix.abs_trace_le_traceNorm`, Physlib
  trace-norm), `‖c‖_* = Σσᵢ` (`traceNorm_eq_sum_singularValues`), then
  Chebyshev `(Σσᵢ)² ≤ (#nonzero σ)·Σσᵢ²` where the nonzero count is the rank
  via `Matrix.IsHermitian.rank_eq_card_non_zero_eigs` on the Hermitian carrier
  `c†c`, and `Σσᵢ² = Σλᵢ(c†c) = tr(c†c) = ‖c‖²_F` by
  `trace_eq_sum_eigenvalues`.  The `r = 1` and `r = 2` readings
  `absSq_trace_le_one_of_rank`, `absSq_trace_le_two_of_rank` are exactly the
  `(1−α)` and `(1−2α)` factor types of the problem's sharp curve;
* **rank-based single-site factor bound** `siteForm_rank_ge`:
  `‖c‖²_F − α|tr c|² ≥ (1−αk)‖c‖²_F` for `rank c ≤ k` and `α ≥ 0`, the
  rank-refined analogue of `siteForm_ge`;
* **sharp mixed-factor assembly** `qForm_kron3_ge_sharp`: for `0 ≤ α ≤ 1/2`
  and product sites with `rank c₁ ≤ 1`, `rank c₂ ≤ 1`, `rank c₃ ≤ 2`
  (the product shadow of the problem's rank ≤ 2 class: a Kronecker product has
  rank `∏ rank cᵢ`, so exactly one site may carry rank two),
  `q_α(c₁⊗c₂⊗c₃) ≥ (1−2α)(1−α)²·∏ᵢ‖cᵢ‖²_F` — **the problem's sharp constant,
  dimension-free, on the product subfamily**, strictly improving the round-4
  `(1−αd)³` bound and saturated exactly by the achiever
  `C* = E₁₁⊗E₁₁⊗(E₁₁+E₂₂)` (numerics check 7; `qForm_achiever_sharp`).

Honest residuals: the extension from the product subfamily to *all*
rank-≤2 operators (the non-product separation argument — first numerical
step in the diagnostic script check 7d/7e), the
open-interval minimizer classification, the expectation bridge, and the
`frobSq`/`SchattenTwo` bridge remain open; see
the research notes.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder InnerProductSpace

open Matrix Qatlib.Concepts.FiniteLocc.LOCCProgram
  Qatlib.Concepts.ChannelTheory.Stinespring

namespace QuantumInformationStructures.WernerThreeCopyReconstruction

variable {D E : ℕ}

/-- Nonnegativity of a real-to-complex cast in the scoped complex order. -/
private theorem ofReal_cpx_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ (((c : ℝ)) : ℂ) := by
  rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  simpa using hc

/-- The partial transpose is subtractive (derived entrywise from the frozen
`partialTranspose_apply`). -/
private theorem partialTranspose_sub' (A B : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    PartialTranspose (A - B) = PartialTranspose A - PartialTranspose B := by
  ext p q
  simp [partialTranspose_apply]

/-- The diagonal indicator sum over `Fin d × Fin d` is `d`. -/
private theorem sum_diag_ones (d : ℕ) :
    ∑ x : Fin d × Fin d, (if x.1 = x.2 then (1 : ℂ) else 0) = (d : ℂ) := by
  have hinner : ∀ i : Fin d,
      ∑ a : Fin d, (if (i, a).1 = (i, a).2 then (1 : ℂ) else 0) = 1 := by
    intro i
    simp
  rw [Fintype.sum_prod_type]
  simp only [hinner]
  simp

/-! ## The flip operator on a bipartite finite system -/

/-- The swap (flip) operator `F` on `Fin d × Fin d`: the entry at
`(p, q)` is `1` exactly when `q` is the componentwise flip of `p`. -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem swapMatrix_apply (d : ℕ) (p q : Fin d × Fin d) :
    swapMatrix d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

theorem omegaMatrix_apply (d : ℕ) (p q : Fin d × Fin d) :
    omegaMatrix d p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := rfl

theorem flip_cond (d : ℕ) (a b : Fin d × Fin d) :
    (a.1 = b.2 ∧ a.2 = b.1) = (b.1 = a.2 ∧ b.2 = a.1) := by
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2.symm, h1.symm⟩

/-- The flip operator is Hermitian. -/
theorem swapMatrix_conjTranspose (d : ℕ) : (swapMatrix d)ᴴ = swapMatrix d := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapMatrix_apply, flip_cond]
  by_cases h : p.1 = q.2 ∧ p.2 = q.1 <;> simp [h]

/-- The flip operator is an involution: `F² = 1`. -/
theorem swapMatrix_mul_swapMatrix (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext p q
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, i)]
  · have h1 : swapMatrix d (i, a) (a, i) = 1 := by simp [swapMatrix_apply]
    have h2 : swapMatrix d (a, i) (j, b) = if i = j ∧ a = b then (1 : ℂ) else 0 := by
      simp only [swapMatrix_apply]
      by_cases hib : i = j <;> by_cases hab : a = b <;> simp [hib, hab]
    have hone : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i, a) (j, b)
        = if i = j ∧ a = b then (1 : ℂ) else 0 := by
      simp [Matrix.one_apply, Prod.ext_iff]
    rw [h1, h2, one_mul, hone]
  · intro x _ hx
    have hzero : swapMatrix d (i, a) x = 0 := by
      simp only [swapMatrix_apply]
      split
      · next h => exact absurd (Prod.ext h.2.symm h.1.symm) hx
      · rfl
    rw [hzero, zero_mul]
  · simp

/-- The flip operator has exactly the `d` diagonal pairs as fixed points. -/
theorem trace_swapMatrix (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  have hdiag : ∀ p : Fin d × Fin d,
      swapMatrix d p p = if p.1 = p.2 then (1 : ℂ) else 0 := by
    intro p
    by_cases h : p.1 = p.2 <;> simp [swapMatrix_apply, h]
  have hsum : ∑ p : Fin d × Fin d, swapMatrix d p p
      = ∑ x : Fin d × Fin d, (if x.1 = x.2 then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl (fun p _ => hdiag p)
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [hsum]
  exact sum_diag_ones d

/-- The frozen maximally-entangled matrix satisfies `ω² = d·ω`
(rank one with eigenvalue `d`). -/
theorem omegaMatrix_mul_omegaMatrix (d : ℕ) :
    omegaMatrix d * omegaMatrix d = ((d : ℂ)) • omegaMatrix d := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [omegaMatrix_apply]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [hp, hq, omegaMatrix_apply]

/-- The frozen `omegaMatrix` is Hermitian, directly from the pinned
`omegaMatrix_posSemidef`. -/
theorem omegaMatrix_isHermitian (d : ℕ) : (omegaMatrix d).IsHermitian :=
  (omegaMatrix_posSemidef d).isHermitian

/-! ## The Werner state -/

/-- The Werner normalization scalar `1/(d·(d−α))` as a complex number,
kept as one canonical term. -/
noncomputable def wernerInv (d : ℕ) (α : ℝ) : ℂ :=
  (((d : ℝ) * ((d : ℝ) - α))⁻¹ : ℂ)

/-- The bipartite Werner state `ρ_α = (I − α·F)/(d·(d−α))` in the problem's
parameterization, on the index type `Fin d × Fin d` matching the frozen
`PartialTranspose` convention (second factor). -/
noncomputable def wernerState (d : ℕ) (α : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  wernerInv d α • (1 - (((α : ℝ)) : ℂ) • swapMatrix d)

theorem wernerInv_nonneg {d : ℕ} {α : ℝ} (h : (0 : ℝ) < ((d : ℝ) - α)) :
    0 ≤ wernerInv d α := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  rw [wernerInv]
  refine inv_nonneg.mpr ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
  exact ofReal_cpx_nonneg (mul_nonneg hd0 h.le)

/-- Positive semidefiniteness of the unscaled Werner operator, via the Gram
identity `I − α·F = (1−α)·I + (α/2)·(I−F)ᴴ(I−F)` valid for `0 ≤ α ≤ 1`. -/
theorem wernerOp_posSemidef {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (d : ℕ) :
    (1 - (((α : ℝ)) : ℂ) • swapMatrix d).PosSemidef := by
  have hexp : (1 - swapMatrix d) * (1 - swapMatrix d)
      = 1 - swapMatrix d - swapMatrix d + 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    rw [swapMatrix_mul_swapMatrix]
    abel
  have hF2 : (1 - swapMatrix d)ᴴ * (1 - swapMatrix d) = (2 : ℂ) • (1 - swapMatrix d) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, swapMatrix_conjTranspose, hexp]
    module
  have hc : (((α / 2 : ℝ)) : ℂ) * (2 : ℂ) = (((α : ℝ)) : ℂ) := by
    have h2c : ((2 : ℂ)) = (((2 : ℝ)) : ℂ) := by simp
    rw [h2c, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hc2 : (((1 - α : ℝ)) : ℂ) = 1 - (((α : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hsplit : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      - (((α : ℝ)) : ℂ) • swapMatrix d
      = (((1 - α : ℝ)) : ℂ) • 1
        + (((α / 2 : ℝ)) : ℂ) • ((1 - swapMatrix d)ᴴ * (1 - swapMatrix d)) := by
    rw [hF2, smul_smul, hc, hc2]
    module
  rw [hsplit]
  have h1 : ((((1 - α : ℝ)) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (ofReal_cpx_nonneg (by linarith))
  have h2 : ((((α / 2 : ℝ)) : ℂ) •
      ((1 - swapMatrix d)ᴴ * (1 - swapMatrix d))).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self _).smul
      (ofReal_cpx_nonneg (by linarith))
  exact h1.add h2

/-- The Werner state is a legal density operator on the bipartite index type:
positive semidefinite with trace one (the frozen `IsDensityOperator` shape,
stated on `Fin d × Fin d` instead of `Fin (d*d)`). -/
theorem werner_state_density {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (wernerState d α).PosSemidef ∧ (wernerState d α).trace = 1 := by
  have hdreal : (0 : ℝ) < (d : ℝ) := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - α) :=
    mul_pos hdreal (by linarith)
  refine ⟨(wernerOp_posSemidef hα0 hα1 d).smul (wernerInv_nonneg (by linarith)), ?_⟩
  rw [wernerState, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    trace_swapMatrix, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    Nat.cast_mul]
  have hdn : ((d : ℂ)) = (((d : ℝ)) : ℂ) := by simp
  have hdneR : ((d : ℝ) - α) ≠ 0 := by
    exact ne_of_gt (by linarith)
  simp only [wernerInv, hdn, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul]
  exact_mod_cast (by field_simp :
    (((d : ℝ) * ((d : ℝ) - α))⁻¹ * ((d : ℝ) * (d : ℝ) - α * (d : ℝ)) = 1))

/-! ## The partial transpose bridge into the frozen vocabulary -/

/-- **Bridge to the frozen library.**  The second-factor partial transpose of
the flip operator is exactly the frozen unnormalized maximally-entangled
matrix `omegaMatrix`, i.e. `F^Γ = |Ω⟩⟨Ω|`. -/
theorem partialTranspose_swapMatrix (d : ℕ) :
    PartialTranspose (swapMatrix d) = omegaMatrix d := by
  ext p q
  simp only [partialTranspose_apply, swapMatrix_apply, omegaMatrix_apply]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;>
    simp [h1, h2, eq_comm]

theorem partialTranspose_one' (d : ℕ) :
    PartialTranspose (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext p q
  simp only [partialTranspose_apply, one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, eq_comm]

/-- The partial transpose of the Werner state, reduced to the frozen
`omegaMatrix` vocabulary. -/
theorem werner_partialTranspose (d : ℕ) (α : ℝ) :
    PartialTranspose (wernerState d α)
      = wernerInv d α • (1 - (((α : ℝ)) : ℂ) • omegaMatrix d) := by
  rw [wernerState, partialTranspose_smul, partialTranspose_sub', partialTranspose_one',
    partialTranspose_smul, partialTranspose_swapMatrix]

/-! ## The NPT threshold -/

/-- The unnormalized maximally-entangled vector `Ω (i, j) = [i = j]`. -/
def omegaVec (d : ℕ) : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem star_omegaVec_dotProduct_omegaVec (d : ℕ) :
    star (omegaVec d) ⬝ᵥ (omegaVec d) = (d : ℂ) := by
  have hstar : star (omegaVec d) = omegaVec d := by
    funext p
    simp only [omegaVec, Pi.star_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  have hinner : ∀ i : Fin d, ∑ a : Fin d,
      ((if (i, a).1 = (i, a).2 then (1 : ℂ) else 0)
        * (if (i, a).1 = (i, a).2 then (1 : ℂ) else 0)) = 1 := by
    intro i
    simp
  rw [hstar, dotProduct, Fintype.sum_prod_type]
  simp only [omegaVec, hinner]
  simp

/-- The maximally-entangled matrix acts on `Ω` as the scalar `d`. -/
theorem omegaMatrix_mulVec_omegaVec (d : ℕ) :
    omegaMatrix d *ᵥ omegaVec d = ((d : ℂ)) • omegaVec d := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, omegaMatrix_apply, omegaVec,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hp : p.1 = p.2 <;> simp [hp, omegaVec]

/-- **NPT below the threshold fails.**  For `0 ≤ α ≤ 1/d` and `d ≥ 2` the
partial transpose of `ρ_α` is positive semidefinite (the state is PPT). -/
theorem werner_ppt_of_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ ((d : ℝ))⁻¹) :
    (PartialTranspose (wernerState d α)).PosSemidef := by
  rw [werner_partialTranspose]
  have hdreal : (0 : ℝ) < (d : ℝ) := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdinvR : ((d : ℝ)) ≠ 0 := hdreal.ne'
  have hinv1 : ((d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdpos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - α) :=
    mul_pos hdreal (by linarith [hd2, hinv1])
  set δ : ℂ := (((d : ℝ))⁻¹ : ℂ) with hδdef
  -- `ω² = d·ω` makes `P = δ·ω` an idempotent Hermitian, hence a Gram square.
  have hstarδ : star δ = δ := by
    rw [hδdef]
    simp
  have hδδ : δ * δ * ((d : ℂ)) = δ := by
    have hreal : (((d : ℝ))⁻¹) * (((d : ℝ))⁻¹) * ((d : ℝ)) = (((d : ℝ))⁻¹) := by
      field_simp
    have hdn : ((d : ℂ)) = (((d : ℝ)) : ℂ) := by simp
    simp only [hδdef, hdn, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact_mod_cast hreal
  have hkey : (δ • omegaMatrix d) * (δ • omegaMatrix d) = δ • omegaMatrix d := by
    rw [smul_mul_smul, omegaMatrix_mul_omegaMatrix, smul_smul, hδδ]
  have hPgram : (δ • omegaMatrix d)ᴴ * (δ • omegaMatrix d) = δ • omegaMatrix d := by
    rw [Matrix.conjTranspose_smul, hstarδ, Matrix.IsHermitian.eq (omegaMatrix_isHermitian d)]
    exact hkey
  have hB : (1 - δ • omegaMatrix d)ᴴ * (1 - δ • omegaMatrix d) = 1 - δ • omegaMatrix d := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstarδ,
      Matrix.IsHermitian.eq (omegaMatrix_isHermitian d)]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul, smul_smul,
      omegaMatrix_mul_omegaMatrix, hδδ]
    module
  -- Split `I − α·ω = (1−αd)·P + (I−P)` with the coefficient identity on `ℝ`.
  have hcoef : (((1 - α * (d : ℝ))) : ℂ) * δ - δ = -(((α : ℝ)) : ℂ) := by
    simp only [hδdef, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact_mod_cast (by field_simp <;> ring :
      ((1 : ℝ) - α * ((d : ℝ))) * (((d : ℝ))⁻¹) - (((d : ℝ))⁻¹) = -α)
  have hsplit : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      - (((α : ℝ)) : ℂ) • omegaMatrix d
      = (((1 - α * (d : ℝ))) : ℂ) • (δ • omegaMatrix d) + (1 - δ • omegaMatrix d) := by
    have hstep : (((1 - α * (d : ℝ))) : ℂ) • (δ • omegaMatrix d) + (1 - δ • omegaMatrix d)
        = 1 + (((((1 - α * (d : ℝ))) : ℂ) * δ) • omegaMatrix d - δ • omegaMatrix d) := by
      rw [smul_smul]
      abel
    rw [hstep, ← sub_smul, hcoef, neg_smul]
    abel
  rw [hsplit]
  have hle : α * (d : ℝ) ≤ 1 := by
    rw [← inv_mul_cancel₀ hdinvR]
    exact mul_le_mul_of_nonneg_right hα1 hdreal.le
  have hcoefnn : (0 : ℝ) ≤ 1 - α * (d : ℝ) := by linarith
  have h1 : ((((1 - α * (d : ℝ))) : ℂ) • (δ • omegaMatrix d)).PosSemidef := by
    have hbase := Matrix.posSemidef_conjTranspose_mul_self (δ • omegaMatrix d)
    rw [hPgram] at hbase
    refine hbase.smul ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact ofReal_cpx_nonneg hcoefnn
  have h2 : ((1 - δ • omegaMatrix d)).PosSemidef := by
    have hbase := Matrix.posSemidef_conjTranspose_mul_self (1 - δ • omegaMatrix d)
    rw [hB] at hbase
    exact hbase
  exact (h1.add h2).smul (wernerInv_nonneg (by linarith [hd2, hinv1]))

/-- **NPT above the threshold.**  For `1/d < α ≤ 1` and `d ≥ 2` the partial
transpose of `ρ_α` has a negative quadratic form on the maximally-entangled
vector `Ω`, hence is not positive semidefinite. -/
theorem werner_npt_of_gt {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα1 : α ≤ 1)
    (hα : ((d : ℝ))⁻¹ < α) :
    ¬ (PartialTranspose (wernerState d α)).PosSemidef := by
  rw [werner_partialTranspose]
  intro hPSD
  have hdreal : (0 : ℝ) < (d : ℝ) := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - α) :=
    mul_pos hdreal (by linarith [hd2])
  have hq := hPSD.dotProduct_mulVec_nonneg (omegaVec d)
  rw [smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, omegaMatrix_mulVec_omegaVec,
    smul_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    star_omegaVec_dotProduct_omegaVec, smul_eq_mul, smul_eq_mul] at hq
  have hlt : (1 : ℝ) < α * (d : ℝ) := by
    rw [inv_lt_iff_one_lt_mul₀ hdreal] at hα
    exact hα
  have hval : ((d : ℝ) * ((d : ℝ) - α))⁻¹ * ((d : ℝ) - α * (d : ℝ) * (d : ℝ)) < 0 := by
    have hT : ((d : ℝ) - α * (d : ℝ) * (d : ℝ))
        = -((d : ℝ) * (α * (d : ℝ) - 1)) := by ring
    have hinvpos : (0 : ℝ) < ((d : ℝ) * ((d : ℝ) - α))⁻¹ := inv_pos.mpr hdpos
    rw [hT, mul_neg, neg_lt_zero]
    exact mul_pos hinvpos (mul_pos hdreal (by linarith))
  have hdn : ((d : ℂ)) = (((d : ℝ)) : ℂ) := by simp
  simp only [wernerInv, hdn, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hq
  have hnn := Complex.nonneg_iff.mp hq
  rw [Complex.ofReal_re] at hnn
  rcases hnn with ⟨hnn1, _⟩
  linarith

/-- **NPT threshold theorem.**  Within the legal Werner state range
`0 ≤ α ≤ 1`, `d ≥ 2`, the state `ρ_α` is NPT exactly above `α = 1/d`. -/
theorem werner_npt_iff {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (¬ (PartialTranspose (wernerState d α)).PosSemidef) ↔ ((d : ℝ))⁻¹ < α := by
  constructor
  · intro hnpt
    by_contra hcon
    push Not at hcon
    exact hnpt (werner_ppt_of_le hd hα0 hcon)
  · exact werner_npt_of_gt hd hα1

/-! ## The three-copy quadratic form -/

/-- The 0/1 indicator of a decidable proposition, as a complex number. -/
def propIndicator (P : Prop) [Decidable P] : ℂ := if P then 1 else 0

theorem propIndicator_eq_one {P : Prop} [Decidable P] (h : P) : propIndicator P = 1 :=
  if_pos h

theorem propIndicator_eq_zero {P : Prop} [Decidable P] (h : ¬ P) : propIndicator P = 0 :=
  if_neg h

/-- An indicator is real 0/1, hence fixed by conjugation. -/
theorem star_propIndicator (P : Prop) [Decidable P] :
    star (propIndicator P) = propIndicator P := by
  by_cases h : P <;> simp [propIndicator, h]

/-- An indicator is idempotent. -/
theorem propIndicator_mul_self (P : Prop) [Decidable P] :
    propIndicator P * propIndicator P = propIndicator P := by
  by_cases h : P <;> simp [propIndicator, h]

/-- The indicator of a reflexive equality is `1`. -/
theorem propIndicator_self {α : Type*} [DecidableEq α] (a : α) :
    propIndicator (a = a) = 1 :=
  propIndicator_eq_one rfl

/-- Products of indicators are indicators of conjunctions. -/
theorem propIndicator_mul (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    propIndicator P * propIndicator Q = propIndicator (P ∧ Q) := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [propIndicator, h1, h2]

/-- Frobenius norm squared of a complex matrix: the sum of squared entry
moduli over all positions, as a complex number (nonnegative by
`frobSq_nonneg`).  This is the problem's `‖·‖_F²` in a directly summable form. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℂ :=
  ∑ p : m × n, star (M p.1 p.2) * M p.1 p.2

/-- The Frobenius square is a sum of `Complex.normSq` casts, hence nonnegative. -/
theorem frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobSq M := by
  have h : ∀ p : m × n, star (M p.1 p.2) * M p.1 p.2
      = (((Complex.normSq (M p.1 p.2) : ℝ)) : ℂ) := by
    intro p
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  simp only [frobSq, h]
  rw [← Complex.ofReal_sum]
  exact ofReal_cpx_nonneg (Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _)

/-- The Frobenius square rescales quadratically: `‖c • M‖² = |c|² ‖M‖²`. -/
theorem frobSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (M : Matrix m n ℂ) :
    frobSq (c • M) = star c * c * frobSq M := by
  have hterm : ∀ p : m × n,
      star ((c • M) p.1 p.2) * (c • M) p.1 p.2
        = star c * c * (star (M p.1 p.2) * M p.1 p.2) := by
    intro p
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul]
    ring
  calc frobSq (c • M)
      = ∑ p : m × n, star ((c • M) p.1 p.2) * (c • M) p.1 p.2 := rfl
    _ = star c * c * ∑ p : m × n, star (M p.1 p.2) * M p.1 p.2 := by
        rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.mul_sum]
    _ = star c * c * frobSq M := rfl

/-- The Frobenius square of the identity counts the diagonal entries. -/
theorem frobSq_one {m : Type*} [Fintype m] [DecidableEq m] :
    frobSq (1 : Matrix m m ℂ) = ((Fintype.card m : ℕ) : ℂ) := by
  have hterm : ∀ p : m × m,
      star ((1 : Matrix m m ℂ) p.1 p.2) * (1 : Matrix m m ℂ) p.1 p.2
        = (if p.1 = p.2 then (1 : ℂ) else 0) := by
    intro p
    by_cases hp : p.1 = p.2 <;> simp [Matrix.one_apply, hp]
  simp only [frobSq, hterm, Fintype.sum_prod_type]
  have h2 : ∀ x : m, ∑ y : m, (if x = y then (1 : ℂ) else 0) = 1 := fun x =>
    Fintype.sum_ite_eq x (fun _ => 1)
  simp only [h2]
  simp

/-- The Frobenius square of a nat-scaled identity: `‖k • 1‖² = k² · #m`. -/
theorem frobSq_natsmul_one (k : ℕ) {m : Type*} [Fintype m] [DecidableEq m] :
    frobSq (((k : ℕ) : ℂ) • (1 : Matrix m m ℂ))
      = ((k * k : ℕ) : ℂ) * ((Fintype.card m : ℕ) : ℂ) := by
  simp only [frobSq_smul, frobSq_one]
  rw [Complex.star_def, Complex.conj_natCast]
  push_cast
  ring

/-- Site-1 partial trace of a three-copy operator: contract the first row
index with the first column index.  The three-copy index type is
`(Fin d × Fin d) × Fin d` (rows `A₁A₂A₃`, columns `B₁B₂B₃`; a triple is
written `(i, j, k)` for `((i, j), k)`). -/
noncomputable def ptrace1 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∑ x : Fin d, C (x, p.1, p.2) (x, q.1, q.2)

/-- Site-2 partial trace. -/
noncomputable def ptrace2 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∑ x : Fin d, C (p.1, x, p.2) (q.1, x, q.2)

/-- Site-3 partial trace. -/
noncomputable def ptrace3 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∑ x : Fin d, C (p.1, p.2, x) (q.1, q.2, x)

/-- Sites-1,2 partial trace. -/
noncomputable def ptrace12 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∑ x : Fin d, ∑ y : Fin d, C (x, y, i) (x, y, j)

/-- Sites-1,3 partial trace. -/
noncomputable def ptrace13 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∑ x : Fin d, ∑ z : Fin d, C (x, i, z) (x, j, z)

/-- Sites-2,3 partial trace. -/
noncomputable def ptrace23 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∑ y : Fin d, ∑ z : Fin d, C (i, y, z) (j, y, z)

/-- Full trace over all three sites, as a scalar. -/
noncomputable def ptrace123 (d : ℕ) (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ℂ :=
  ∑ p : Fin d × Fin d × Fin d, C p p

theorem ptrace1_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace1 d (c • C) = c • ptrace1 d C := by
  ext p q
  simp [ptrace1, Finset.mul_sum]

theorem ptrace2_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace2 d (c • C) = c • ptrace2 d C := by
  ext p q
  simp [ptrace2, Finset.mul_sum]

theorem ptrace3_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace3 d (c • C) = c • ptrace3 d C := by
  ext p q
  simp [ptrace3, Finset.mul_sum]

theorem ptrace12_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace12 d (c • C) = c • ptrace12 d C := by
  ext i j
  simp [ptrace12, Finset.mul_sum]

theorem ptrace13_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace13 d (c • C) = c • ptrace13 d C := by
  ext i j
  simp [ptrace13, Finset.mul_sum]

theorem ptrace23_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace23 d (c • C) = c • ptrace23 d C := by
  ext i j
  simp [ptrace23, Finset.mul_sum]

theorem ptrace123_smul (d : ℕ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    ptrace123 d (c • C) = c * ptrace123 d C := by
  simp [ptrace123, Finset.mul_sum]

/-- **The three-copy quadratic form of the problem statement.**
`q_α(C) = Σ_{S ⊆ {1,2,3}} (−α)^|S| ‖Tr_S C‖_F²` expanded by subset cardinality:
one empty-set term, three single-site terms, three two-site terms and one
full-trace term.  Rows of `C` index `A₁A₂A₃`, columns index `B₁B₂B₃`, and
`Tr_S` contracts, for each site `i ∈ S`, the row site index with the column
site index (the problem's `A₁A₂A₃ | B₁B₂B₃` bipartition). -/
noncomputable def qForm (d : ℕ) (α : ℝ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) : ℂ :=
  frobSq C
    + ((((-α : ℝ)^1 : ℝ) : ℂ)
        * (frobSq (ptrace1 d C) + frobSq (ptrace2 d C) + frobSq (ptrace3 d C)))
    + ((((-α : ℝ)^2 : ℝ) : ℂ)
        * (frobSq (ptrace12 d C) + frobSq (ptrace13 d C) + frobSq (ptrace23 d C)))
    + ((((-α : ℝ)^3 : ℝ) : ℂ)
        * (star (ptrace123 d C) * ptrace123 d C))

/-- **Structural lemma (`S = ∅` term).**  At `α = 0` only the empty-set term
survives: `q_0(C) = ‖C‖_F²`. -/
theorem qForm_zero_alpha (d : ℕ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    qForm d 0 C = frobSq C := by
  simp [qForm, pow_one, pow_two, pow_three, neg_zero, zero_mul]

/-- **Structural lemma (quadratic homogeneity).**  `q_α(c • C) = |c|² q_α(C)`,
so the unit-Frobenius normalization of the problem statement is a genuine rescaling. -/
theorem qForm_smul (d : ℕ) (α : ℝ) (c : ℂ)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ) :
    qForm d α (c • C) = star c * c * qForm d α C := by
  simp only [qForm, ptrace1_smul, ptrace2_smul, ptrace3_smul, ptrace12_smul, ptrace13_smul,
    ptrace23_smul, ptrace123_smul, frobSq_smul, star_mul]
  ring

/-! ### First block: the identity operator (maximally entangled witness) -/

theorem ptrace1_one (d : ℕ) :
    ptrace1 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ)) • 1 := by
  ext p q
  by_cases h : p.1 = q.1 ∧ p.2 = q.2 <;>
    simp [ptrace1, Matrix.one_apply, Prod.ext_iff, h]

theorem ptrace2_one (d : ℕ) :
    ptrace2 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ)) • 1 := by
  ext p q
  by_cases h : p.1 = q.1 ∧ p.2 = q.2 <;>
    simp [ptrace2, Matrix.one_apply, Prod.ext_iff, h]

theorem ptrace3_one (d : ℕ) :
    ptrace3 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ)) • 1 := by
  ext p q
  by_cases h : p.1 = q.1 ∧ p.2 = q.2 <;>
    simp [ptrace3, Matrix.one_apply, Prod.ext_iff, h]

theorem ptrace12_one (d : ℕ) :
    ptrace12 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d * d : ℕ) : ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [ptrace12, Matrix.one_apply, h]

theorem ptrace13_one (d : ℕ) :
    ptrace13 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d * d : ℕ) : ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [ptrace13, Matrix.one_apply, h]

theorem ptrace23_one (d : ℕ) :
    ptrace23 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d * d : ℕ) : ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [ptrace23, Matrix.one_apply, h]

theorem ptrace123_one (d : ℕ) :
    ptrace123 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d * d * d : ℕ) : ℂ) := by
  simp [ptrace123, Matrix.one_apply, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **First block (identity).**  The value of `q_α` on the identity operator
(the vectorization of the maximally entangled state across `A|B`) is
`d³ (1 − αd)³`, the cube of the single-copy NPT witness value up to the
`d³` Frobenius scale. -/
theorem qForm_one (d : ℕ) (α : ℝ) :
    qForm d α (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ))^3 * (1 - (((α : ℝ)) : ℂ) * ((d : ℂ)))^3 := by
  have h0 : frobSq (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ))^3 := by
    rw [frobSq_one, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h1 : frobSq (ptrace1 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^4 := by
    rw [ptrace1_one, frobSq_natsmul_one, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h2 : frobSq (ptrace2 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^4 := by
    rw [ptrace2_one, frobSq_natsmul_one, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h3 : frobSq (ptrace3 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^4 := by
    rw [ptrace3_one, frobSq_natsmul_one, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h12 : frobSq (ptrace12 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^5 := by
    rw [ptrace12_one, frobSq_natsmul_one, Fintype.card_fin]
    push_cast
    ring
  have h13 : frobSq (ptrace13 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^5 := by
    rw [ptrace13_one, frobSq_natsmul_one, Fintype.card_fin]
    push_cast
    ring
  have h23 : frobSq (ptrace23 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
      = ((d : ℂ))^5 := by
    rw [ptrace23_one, frobSq_natsmul_one, Fintype.card_fin]
    push_cast
    ring
  have h123 : star (ptrace123 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ))
        * ptrace123 d (1 : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
      = ((d : ℂ))^6 := by
    rw [ptrace123_one, Complex.star_def, Complex.conj_natCast]
    push_cast
    ring
  rw [qForm, h0, h1, h2, h3, h12, h13, h23, h123]
  have hc1 : ((((-α : ℝ)^1 : ℝ) : ℂ)) = -(((α : ℝ)) : ℂ) := by
    rw [pow_one, Complex.ofReal_neg]
  have hc2 : ((((-α : ℝ)^2 : ℝ) : ℂ)) = (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) := by
    rw [pow_two, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hc3 : ((((-α : ℝ)^3 : ℝ) : ℂ))
      = -((((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ)) := by
    rw [pow_three, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [hc1, hc2, hc3]
  ring

/-! ### Achiever value helpers (private sum machinery) -/

private theorem star_two : star ((2 : ℂ)) = 2 := by norm_num

private theorem sum_propIndicator_eq {d : ℕ} (a : Fin d) :
    ∑ x : Fin d, propIndicator (x = a) = 1 := by
  simp only [propIndicator]
  exact Fintype.sum_ite_eq' a (fun _ => 1)

private theorem sum_propIndicator_two {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    ∑ x : Fin d, propIndicator (x = a ∨ x = b) = 2 := by
  have hsplit : ∀ x : Fin d, propIndicator (x = a ∨ x = b)
      = propIndicator (x = a) + propIndicator (x = b) := by
    intro x
    by_cases h1 : x = a
    · have h2 : x ≠ b := fun h => hab (h1.symm.trans h)
      simp [propIndicator, h1, h2, hab]
    · by_cases h2 : x = b
      · simp [propIndicator, h1, h2, Ne.symm hab]
      · simp [propIndicator, h1, h2]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
    sum_propIndicator_eq a, sum_propIndicator_eq b]
  norm_num

private theorem sum_propIndicator_sq {d : ℕ} (a : Fin d) :
    ∑ x : Fin d, propIndicator (x = a) * propIndicator (x = a) = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => propIndicator_mul_self _), sum_propIndicator_eq]

/-- Diagonal indicator sum, orientation `a = x` (fixed `a`, summed `x`). -/
private theorem sum_indicator_diag {d : ℕ} (g : Fin d → ℂ) (a : Fin d) :
    ∑ x : Fin d, propIndicator (a = x) * g x = g a := by
  have h : ∀ x : Fin d, propIndicator (a = x) * g x
      = (if a = x then g x else 0) := by
    intro x; by_cases hx : a = x <;> simp [propIndicator, hx]
  simp only [h]
  exact Fintype.sum_ite_eq a g

private theorem sum_indicator_diagR {d : ℕ} (g : Fin d → ℂ) (a : Fin d) :
    ∑ x : Fin d, propIndicator (x = a) * g x = g a := by
  have h : ∀ x : Fin d, propIndicator (x = a) * g x
      = (if x = a then g x else 0) := by
    intro x; by_cases hx : x = a <;> simp [propIndicator, hx]
  simp only [h]
  exact Fintype.sum_ite_eq' a g

/-- Factorized double sum: independent factors separate. -/
private theorem sum_mul_prod {m n : Type*} [Fintype m] [Fintype n] (F : m → ℂ) (g : n → ℂ) :
    ∑ x : m, ∑ y : n, F x * g y = (∑ x : m, F x) * (∑ y : n, g y) := by
  have h : ∀ x : m, ∑ y : n, F x * g y = F x * ∑ y : n, g y := by
    intro x
    calc ∑ y : n, F x * g y = ∑ y : n, F x * g y := rfl
      _ = F x * ∑ y : n, g y := by rw [← Finset.mul_sum]
  simp only [h]
  calc ∑ x : m, F x * ∑ y : n, g y = (∑ x : m, F x) * ∑ y : n, g y := by
        rw [← Finset.sum_mul]
    _ = (∑ x : m, F x) * (∑ y : n, g y) := rfl

private theorem ofReal_neg_pow_one (α : ℝ) :
    ((((-α : ℝ)^1 : ℝ) : ℂ)) = -(((α : ℝ)) : ℂ) := by
  rw [pow_one, Complex.ofReal_neg]

private theorem ofReal_neg_pow_two (α : ℝ) :
    ((((-α : ℝ)^2 : ℝ) : ℂ)) = (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) := by
  rw [pow_two, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem ofReal_neg_pow_three (α : ℝ) :
    ((((-α : ℝ)^3 : ℝ) : ℂ))
      = -((((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ)) := by
  rw [pow_three, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- The sharp-curve achiever `C* = E₁₁ ⊗ E₁₁ ⊗ (E₁₁ + E₂₂)` of the problem's
endpoint theorem, anchored at two explicit site-3 points `a ≠ b`: the
three-site operator whose only nonzero entries are the value `1` at the
diagonal positions `(a,a,a)` and `(a,a,b)`.  (The problem's literal `C*` is the
instance `a = 0, b = 1` at `d ≥ 2`; the anchor form avoids index literals.)
The exact numeric verification (the diagnostic script)
shows `q_α(C*) = (1−2α)(1−α)² ‖C*‖²_F`, the sharp curve value. -/
def achieverC (d : ℕ) (a b : Fin d) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (u₁, u₂, u₃), (v₁, v₂, v₃) =>
      propIndicator (u₁ = a) * propIndicator (v₁ = a)
        * propIndicator (u₂ = a) * propIndicator (v₂ = a)
        * propIndicator (u₃ = v₃) * propIndicator (v₃ = a ∨ v₃ = b)

theorem achieverC_apply (d : ℕ) (a b : Fin d) (p q : Fin d × Fin d × Fin d) :
    achieverC d a b p q =
      propIndicator (p.1 = a) * propIndicator (q.1 = a)
        * propIndicator (p.2.1 = a) * propIndicator (q.2.1 = a)
        * propIndicator (p.2.2 = q.2.2) * propIndicator (q.2.2 = a ∨ q.2.2 = b) := by
  obtain ⟨u₁, u₂, u₃⟩ := p
  obtain ⟨v₁, v₂, v₃⟩ := q
  rfl

theorem ptrace1_achiever (d : ℕ) (a b : Fin d) (p q : Fin d × Fin d) :
    ptrace1 d (achieverC d a b) p q =
      propIndicator (p.1 = a) * propIndicator (q.1 = a)
        * propIndicator (p.2 = q.2) * propIndicator (q.2 = a ∨ q.2 = b) := by
  have hrest : ∀ x : Fin d, achieverC d a b (x, p.1, p.2) (x, q.1, q.2)
      = (propIndicator (x = a) * propIndicator (x = a))
        * (propIndicator (p.1 = a) * propIndicator (q.1 = a)
          * propIndicator (p.2 = q.2) * propIndicator (q.2 = a ∨ q.2 = b)) := by
    intro x
    rw [achieverC_apply]
    dsimp only
    ring
  show ∑ x : Fin d, achieverC d a b (x, p.1, p.2) (x, q.1, q.2) = _
  rw [Finset.sum_congr rfl (fun x _ => hrest x), ← Finset.sum_mul, sum_propIndicator_sq]
  simp

theorem ptrace2_achiever (d : ℕ) (a b : Fin d) (p q : Fin d × Fin d) :
    ptrace2 d (achieverC d a b) p q =
      propIndicator (p.1 = a) * propIndicator (q.1 = a)
        * propIndicator (p.2 = q.2) * propIndicator (q.2 = a ∨ q.2 = b) := by
  have hrest : ∀ x : Fin d, achieverC d a b (p.1, x, p.2) (q.1, x, q.2)
      = (propIndicator (x = a) * propIndicator (x = a))
        * (propIndicator (p.1 = a) * propIndicator (q.1 = a)
          * propIndicator (p.2 = q.2) * propIndicator (q.2 = a ∨ q.2 = b)) := by
    intro x
    rw [achieverC_apply]
    dsimp only
    ring
  show ∑ x : Fin d, achieverC d a b (p.1, x, p.2) (q.1, x, q.2) = _
  rw [Finset.sum_congr rfl (fun x _ => hrest x), ← Finset.sum_mul, sum_propIndicator_sq]
  simp

theorem ptrace3_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) (p q : Fin d × Fin d) :
    ptrace3 d (achieverC d a b) p q
      = ((2 : ℂ)) * propIndicator (p.1 = a) * propIndicator (q.1 = a)
        * propIndicator (p.2 = a) * propIndicator (q.2 = a) := by
  have hrest : ∀ x : Fin d, achieverC d a b (p.1, p.2, x) (q.1, q.2, x)
      = propIndicator (x = a ∨ x = b)
        * (propIndicator (p.1 = a) * propIndicator (q.1 = a)
          * propIndicator (p.2 = a) * propIndicator (q.2 = a)) := by
    intro x
    have hx : propIndicator (x = x) = 1 := propIndicator_eq_one rfl
    rw [achieverC_apply]
    dsimp only
    rw [hx]
    ring
  show ∑ x : Fin d, achieverC d a b (p.1, p.2, x) (q.1, q.2, x) = _
  rw [Finset.sum_congr rfl (fun x _ => hrest x), ← Finset.sum_mul,
    sum_propIndicator_two a b hab]
  ring

theorem ptrace12_achiever (d : ℕ) (a b : Fin d) (i j : Fin d) :
    ptrace12 d (achieverC d a b) i j
      = propIndicator (i = j) * propIndicator (j = a ∨ j = b) := by
  have hrest : ∀ x y : Fin d, achieverC d a b (x, y, i) (x, y, j)
      = (propIndicator (x = a) * propIndicator (x = a))
        * ((propIndicator (y = a) * propIndicator (y = a))
          * (propIndicator (i = j) * propIndicator (j = a ∨ j = b))) := by
    intro x y
    rw [achieverC_apply]
    dsimp only
    ring
  show ∑ x : Fin d, ∑ y : Fin d, achieverC d a b (x, y, i) (x, y, j) = _
  have h2 : ∀ x : Fin d, ∑ y : Fin d,
      (propIndicator (x = a) * propIndicator (x = a))
        * ((propIndicator (y = a) * propIndicator (y = a))
          * (propIndicator (i = j) * propIndicator (j = a ∨ j = b)))
      = (propIndicator (x = a) * propIndicator (x = a))
          * (propIndicator (i = j) * propIndicator (j = a ∨ j = b)) := by
    intro x
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_propIndicator_sq, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hrest x y)),
    Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.sum_mul, sum_propIndicator_sq,
    one_mul]

theorem ptrace13_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) (i j : Fin d) :
    ptrace13 d (achieverC d a b) i j
      = ((2 : ℂ)) * propIndicator (i = a) * propIndicator (j = a) := by
  have hrest : ∀ x z : Fin d, achieverC d a b (x, i, z) (x, j, z)
      = (propIndicator (x = a) * propIndicator (x = a))
        * (propIndicator (z = a ∨ z = b)
          * (propIndicator (i = a) * propIndicator (j = a))) := by
    intro x z
    have hz : propIndicator (z = z) = 1 := propIndicator_eq_one rfl
    rw [achieverC_apply]
    dsimp only
    rw [hz]
    ring
  show ∑ x : Fin d, ∑ z : Fin d, achieverC d a b (x, i, z) (x, j, z) = _
  have h2 : ∀ x : Fin d, ∑ z : Fin d,
      (propIndicator (x = a) * propIndicator (x = a))
        * (propIndicator (z = a ∨ z = b)
          * (propIndicator (i = a) * propIndicator (j = a)))
      = (propIndicator (x = a) * propIndicator (x = a))
          * ((2 : ℂ) * (propIndicator (i = a) * propIndicator (j = a))) := by
    intro x
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_propIndicator_two a b hab]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => hrest x z)),
    Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.sum_mul, sum_propIndicator_sq,
    one_mul]
  ring

theorem ptrace23_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) (i j : Fin d) :
    ptrace23 d (achieverC d a b) i j
      = ((2 : ℂ)) * propIndicator (i = a) * propIndicator (j = a) := by
  have hrest : ∀ y z : Fin d, achieverC d a b (i, y, z) (j, y, z)
      = (propIndicator (y = a) * propIndicator (y = a))
        * (propIndicator (z = a ∨ z = b)
          * (propIndicator (i = a) * propIndicator (j = a))) := by
    intro y z
    have hz : propIndicator (z = z) = 1 := propIndicator_eq_one rfl
    rw [achieverC_apply]
    dsimp only
    rw [hz]
    ring
  show ∑ y : Fin d, ∑ z : Fin d, achieverC d a b (i, y, z) (j, y, z) = _
  have h2 : ∀ y : Fin d, ∑ z : Fin d,
      (propIndicator (y = a) * propIndicator (y = a))
        * (propIndicator (z = a ∨ z = b)
          * (propIndicator (i = a) * propIndicator (j = a)))
      = (propIndicator (y = a) * propIndicator (y = a))
          * ((2 : ℂ) * (propIndicator (i = a) * propIndicator (j = a))) := by
    intro y
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_propIndicator_two a b hab]
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => hrest y z)),
    Finset.sum_congr rfl (fun y _ => h2 y), ← Finset.sum_mul, sum_propIndicator_sq,
    one_mul]
  ring

theorem ptrace123_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    ptrace123 d (achieverC d a b) = 2 := by
  have hrest : ∀ p : Fin d × Fin d × Fin d, achieverC d a b p p
      = (propIndicator (p.1 = a) * propIndicator (p.1 = a))
        * ((propIndicator (p.2.1 = a) * propIndicator (p.2.1 = a))
          * propIndicator (p.2.2 = a ∨ p.2.2 = b)) := by
    intro p
    rw [achieverC_apply, propIndicator_self p.2.2, mul_one]
    ring
  have h3 : ∀ u₁ u₂ : Fin d, ∑ u₃ : Fin d,
      (propIndicator (u₁ = a) * propIndicator (u₁ = a))
        * ((propIndicator (u₂ = a) * propIndicator (u₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b))
      = (propIndicator (u₁ = a) * propIndicator (u₁ = a))
          * ((propIndicator (u₂ = a) * propIndicator (u₂ = a)) * ((2 : ℂ))) := by
    intro u₁ u₂
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_propIndicator_two a b hab]
  have h2 : ∀ u₁ : Fin d, ∑ u₂ : Fin d,
      (propIndicator (u₁ = a) * propIndicator (u₁ = a))
        * ((propIndicator (u₂ = a) * propIndicator (u₂ = a)) * ((2 : ℂ)))
      = (propIndicator (u₁ = a) * propIndicator (u₁ = a)) * ((2 : ℂ)) := by
    intro u₁
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_propIndicator_sq]
    norm_num
  show ∑ p : Fin d × Fin d × Fin d, achieverC d a b p p = 2
  rw [Finset.sum_congr rfl (fun p _ => hrest p)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => h3 u₁ u₂))]
  rw [Finset.sum_congr rfl (fun u₁ _ => h2 u₁)]
  rw [← Finset.sum_mul, sum_propIndicator_sq]
  norm_num

private theorem star_entry_two (P Q : Prop) [Decidable P] [Decidable Q] :
    star (((2 : ℂ)) * propIndicator P * propIndicator Q)
      * (((2 : ℂ)) * propIndicator P * propIndicator Q)
    = ((4 : ℂ)) * propIndicator P * propIndicator Q := by
  by_cases h1 : P
  · by_cases h2 : Q
    · simp only [propIndicator_eq_one h1, propIndicator_eq_one h2]; norm_num
    · simp only [propIndicator_eq_one h1, propIndicator_eq_zero h2]; norm_num
  · by_cases h2 : Q
    · simp only [propIndicator_eq_zero h1, propIndicator_eq_one h2]; norm_num
    · simp only [propIndicator_eq_zero h1, propIndicator_eq_zero h2]; norm_num

private theorem star_entry_four_flat (P Q R S : Prop) [Decidable P] [Decidable Q]
    [Decidable R] [Decidable S] :
    star (((2 : ℂ)) * propIndicator P * propIndicator Q * propIndicator R
        * propIndicator S)
      * (((2 : ℂ)) * propIndicator P * propIndicator Q * propIndicator R
        * propIndicator S)
    = ((4 : ℂ)) * propIndicator P * propIndicator Q * propIndicator R
        * propIndicator S := by
  by_cases h1 : P
  · by_cases h2 : Q
    · by_cases h3 : R
      · by_cases h4 : S
        · simp only [propIndicator_eq_one h1, propIndicator_eq_one h2,
            propIndicator_eq_one h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_one h1, propIndicator_eq_one h2,
            propIndicator_eq_one h3, propIndicator_eq_zero h4]; norm_num
      · by_cases h4 : S
        · simp only [propIndicator_eq_one h1, propIndicator_eq_one h2,
            propIndicator_eq_zero h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_one h1, propIndicator_eq_one h2,
            propIndicator_eq_zero h3, propIndicator_eq_zero h4]; norm_num
    · by_cases h3 : R
      · by_cases h4 : S
        · simp only [propIndicator_eq_one h1, propIndicator_eq_zero h2,
            propIndicator_eq_one h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_one h1, propIndicator_eq_zero h2,
            propIndicator_eq_one h3, propIndicator_eq_zero h4]; norm_num
      · by_cases h4 : S
        · simp only [propIndicator_eq_one h1, propIndicator_eq_zero h2,
            propIndicator_eq_zero h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_one h1, propIndicator_eq_zero h2,
            propIndicator_eq_zero h3, propIndicator_eq_zero h4]; norm_num
  · by_cases h2 : Q
    · by_cases h3 : R
      · by_cases h4 : S
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_one h2,
            propIndicator_eq_one h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_one h2,
            propIndicator_eq_one h3, propIndicator_eq_zero h4]; norm_num
      · by_cases h4 : S
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_one h2,
            propIndicator_eq_zero h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_one h2,
            propIndicator_eq_zero h3, propIndicator_eq_zero h4]; norm_num
    · by_cases h3 : R
      · by_cases h4 : S
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_zero h2,
            propIndicator_eq_one h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_zero h2,
            propIndicator_eq_one h3, propIndicator_eq_zero h4]; norm_num
      · by_cases h4 : S
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_zero h2,
            propIndicator_eq_zero h3, propIndicator_eq_one h4]; norm_num
        · simp only [propIndicator_eq_zero h1, propIndicator_eq_zero h2,
            propIndicator_eq_zero h3, propIndicator_eq_zero h4]; norm_num

theorem frobSq_ptrace12_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace12 d (achieverC d a b)) = 2 := by
  have hterm : ∀ r : Fin d × Fin d,
      star (ptrace12 d (achieverC d a b) r.1 r.2) * ptrace12 d (achieverC d a b) r.1 r.2
        = propIndicator (r.1 = r.2) * propIndicator (r.2 = a ∨ r.2 = b) := by
    intro r
    rw [ptrace12_achiever, propIndicator_mul, star_propIndicator, propIndicator_mul_self,
      ← propIndicator_mul]
  have h2 : ∀ x : Fin d, ∑ y : Fin d,
      propIndicator (x = y) * propIndicator (y = a ∨ y = b)
      = propIndicator (x = a ∨ x = b) := fun x =>
    sum_indicator_diag (fun y => propIndicator (y = a ∨ y = b)) x
  show ∑ r : Fin d × Fin d,
      star (ptrace12 d (achieverC d a b) r.1 r.2) * ptrace12 d (achieverC d a b) r.1 r.2 = 2
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  exact sum_propIndicator_two a b hab

theorem frobSq_ptrace13_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace13 d (achieverC d a b)) = 4 := by
  have hterm : ∀ r : Fin d × Fin d,
      star (ptrace13 d (achieverC d a b) r.1 r.2) * ptrace13 d (achieverC d a b) r.1 r.2
        = ((4 : ℂ)) * propIndicator (r.1 = a) * propIndicator (r.2 = a) := by
    intro r
    rw [ptrace13_achiever d a b hab]
    exact star_entry_two _ _
  have h2 : ∀ x : Fin d, ∑ y : Fin d,
      ((4 : ℂ)) * propIndicator (x = a) * propIndicator (y = a)
      = ((4 : ℂ)) * propIndicator (x = a) := by
    intro x
    rw [← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  show ∑ r : Fin d × Fin d,
      star (ptrace13 d (achieverC d a b) r.1 r.2) * ptrace13 d (achieverC d a b) r.1 r.2 = 4
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  rw [← Finset.mul_sum, sum_propIndicator_eq]
  norm_num

theorem frobSq_ptrace23_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace23 d (achieverC d a b)) = 4 := by
  have hterm : ∀ r : Fin d × Fin d,
      star (ptrace23 d (achieverC d a b) r.1 r.2) * ptrace23 d (achieverC d a b) r.1 r.2
        = ((4 : ℂ)) * propIndicator (r.1 = a) * propIndicator (r.2 = a) := by
    intro r
    rw [ptrace23_achiever d a b hab]
    exact star_entry_two _ _
  have h2 : ∀ x : Fin d, ∑ y : Fin d,
      ((4 : ℂ)) * propIndicator (x = a) * propIndicator (y = a)
      = ((4 : ℂ)) * propIndicator (x = a) := by
    intro x
    rw [← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  show ∑ r : Fin d × Fin d,
      star (ptrace23 d (achieverC d a b) r.1 r.2) * ptrace23 d (achieverC d a b) r.1 r.2 = 4
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  rw [← Finset.mul_sum, sum_propIndicator_eq]
  norm_num

theorem frobSq_ptrace1_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace1 d (achieverC d a b)) = 2 := by
  have hterm : ∀ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace1 d (achieverC d a b) r.1 r.2) * ptrace1 d (achieverC d a b) r.1 r.2
        = propIndicator (r.1.1 = a) * propIndicator (r.2.1 = a)
            * propIndicator (r.1.2 = r.2.2) * propIndicator (r.2.2 = a ∨ r.2.2 = b) := by
    intro r
    rw [ptrace1_achiever, propIndicator_mul, propIndicator_mul, propIndicator_mul,
      star_propIndicator, propIndicator_mul_self, ← propIndicator_mul,
      ← propIndicator_mul, ← propIndicator_mul]
  have hreg : ∀ p₁ q₁ p₂ q₂ : Fin d,
      propIndicator (p₁ = a) * propIndicator (q₁ = a)
          * propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b)
      = (propIndicator (p₁ = a) * propIndicator (q₁ = a))
          * (propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b)) := by
    intro p₁ q₁ p₂ q₂; ring
  have hq2 : ∀ p₁ p₂ q₁ : Fin d, ∑ q₂ : Fin d,
      (propIndicator (p₁ = a) * propIndicator (q₁ = a))
        * (propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b))
      = (propIndicator (p₁ = a) * propIndicator (q₁ = a))
          * propIndicator (p₂ = a ∨ p₂ = b) := by
    intro p₁ p₂ q₁
    rw [← Finset.mul_sum, sum_indicator_diag]
  have hq1 : ∀ p₁ p₂ : Fin d, ∑ q₁ : Fin d,
      (propIndicator (p₁ = a) * propIndicator (q₁ = a))
        * propIndicator (p₂ = a ∨ p₂ = b)
      = propIndicator (p₁ = a) * propIndicator (p₂ = a ∨ p₂ = b) := by
    intro p₁ p₂
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  have hp2 : ∀ p₁ : Fin d, ∑ p₂ : Fin d,
      propIndicator (p₁ = a) * propIndicator (p₂ = a ∨ p₂ = b)
      = propIndicator (p₁ = a) * ((2 : ℂ)) := by
    intro p₁
    rw [← Finset.mul_sum, sum_propIndicator_two a b hab]
  show ∑ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace1 d (achieverC d a b) r.1 r.2) * ptrace1 d (achieverC d a b) r.1 r.2 = 2
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
      Finset.sum_congr rfl (fun q₁ _ => Finset.sum_congr rfl
        (fun q₂ _ => hreg p₁ q₁ p₂ q₂))))]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
      Finset.sum_congr rfl (fun q₁ _ => hq2 p₁ p₂ q₁)))]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => hq1 p₁ p₂))]
  rw [Finset.sum_congr rfl (fun p₁ _ => hp2 p₁)]
  rw [← Finset.sum_mul, sum_propIndicator_eq]
  norm_num

theorem frobSq_ptrace2_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace2 d (achieverC d a b)) = 2 := by
  have hterm : ∀ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace2 d (achieverC d a b) r.1 r.2) * ptrace2 d (achieverC d a b) r.1 r.2
        = propIndicator (r.1.1 = a) * propIndicator (r.2.1 = a)
            * propIndicator (r.1.2 = r.2.2) * propIndicator (r.2.2 = a ∨ r.2.2 = b) := by
    intro r
    rw [ptrace2_achiever, propIndicator_mul, propIndicator_mul, propIndicator_mul,
      star_propIndicator, propIndicator_mul_self, ← propIndicator_mul,
      ← propIndicator_mul, ← propIndicator_mul]
  have hreg : ∀ p₁ q₁ p₂ q₂ : Fin d,
      propIndicator (p₁ = a) * propIndicator (q₁ = a)
          * propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b)
      = (propIndicator (p₁ = a) * propIndicator (q₁ = a))
          * (propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b)) := by
    intro p₁ q₁ p₂ q₂; ring
  have hq2 : ∀ p₁ p₂ q₁ : Fin d, ∑ q₂ : Fin d,
      (propIndicator (p₁ = a) * propIndicator (q₁ = a))
        * (propIndicator (p₂ = q₂) * propIndicator (q₂ = a ∨ q₂ = b))
      = (propIndicator (p₁ = a) * propIndicator (q₁ = a))
          * propIndicator (p₂ = a ∨ p₂ = b) := by
    intro p₁ p₂ q₁
    rw [← Finset.mul_sum, sum_indicator_diag]
  have hq1 : ∀ p₁ p₂ : Fin d, ∑ q₁ : Fin d,
      (propIndicator (p₁ = a) * propIndicator (q₁ = a))
        * propIndicator (p₂ = a ∨ p₂ = b)
      = propIndicator (p₁ = a) * propIndicator (p₂ = a ∨ p₂ = b) := by
    intro p₁ p₂
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  have hp2 : ∀ p₁ : Fin d, ∑ p₂ : Fin d,
      propIndicator (p₁ = a) * propIndicator (p₂ = a ∨ p₂ = b)
      = propIndicator (p₁ = a) * ((2 : ℂ)) := by
    intro p₁
    rw [← Finset.mul_sum, sum_propIndicator_two a b hab]
  show ∑ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace2 d (achieverC d a b) r.1 r.2) * ptrace2 d (achieverC d a b) r.1 r.2 = 2
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
      Finset.sum_congr rfl (fun q₁ _ => Finset.sum_congr rfl
        (fun q₂ _ => hreg p₁ q₁ p₂ q₂))))]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
      Finset.sum_congr rfl (fun q₁ _ => hq2 p₁ p₂ q₁)))]
  rw [Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => hq1 p₁ p₂))]
  rw [Finset.sum_congr rfl (fun p₁ _ => hp2 p₁)]
  rw [← Finset.sum_mul, sum_propIndicator_eq]
  norm_num

set_option maxHeartbeats 800000 in
theorem frobSq_ptrace3_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace3 d (achieverC d a b)) = 4 := by
  have hterm : ∀ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace3 d (achieverC d a b) r.1 r.2) * ptrace3 d (achieverC d a b) r.1 r.2
        = ((4 : ℂ)) * propIndicator (r.1.1 = a) * propIndicator (r.2.1 = a)
            * propIndicator (r.1.2 = a) * propIndicator (r.2.2 = a) := by
    intro r
    rw [ptrace3_achiever d a b hab]
    exact star_entry_four_flat _ _ _ _
  have hq2 : ∀ p₁ q₁ p₂ : Fin d, ∑ q₂ : Fin d,
      ((4 : ℂ)) * propIndicator (p₁ = a) * propIndicator (q₁ = a)
        * propIndicator (p₂ = a) * propIndicator (q₂ = a)
      = ((4 : ℂ)) * propIndicator (p₁ = a) * propIndicator (q₁ = a)
          * propIndicator (p₂ = a) := by
    intro p₁ q₁ p₂
    rw [← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  have hq1 : ∀ p₁ q₁ : Fin d, ∑ q₁' : Fin d,
      ((4 : ℂ)) * propIndicator (p₁ = a) * propIndicator (q₁' = a)
        * propIndicator (q₁ = a)
      = ((4 : ℂ)) * propIndicator (p₁ = a) * propIndicator (q₁ = a) := by
    intro p₁ q₁
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  have hp2 : ∀ p₁ : Fin d, ∑ p₂ : Fin d,
      ((4 : ℂ)) * propIndicator (p₁ = a) * propIndicator (p₂ = a)
      = ((4 : ℂ)) * propIndicator (p₁ = a) := by
    intro p₁
    rw [← Finset.mul_sum, sum_propIndicator_eq, mul_one]
  show ∑ r : (Fin d × Fin d) × (Fin d × Fin d),
      star (ptrace3 d (achieverC d a b) r.1 r.2) * ptrace3 d (achieverC d a b) r.1 r.2 = 4
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hq2]
  simp only [hq1]
  simp only [hp2]
  rw [← Finset.mul_sum, sum_propIndicator_eq]
  norm_num

/-! ## The flat-index density certificate -/

/-- Positive semidefiniteness transports through matrix reindexing by an
equivalence: the first step of the `Fin d × Fin d ≃ Fin (d*d)` bridge. -/
theorem posSemidef_reindex {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m]
    [DecidableEq m'] (e : m ≃ m') {M : Matrix m m ℂ} :
    (Matrix.reindex e e M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    have hc : (Matrix.reindex e e M).submatrix e e = M := by
      simp [Matrix.reindex_apply, Matrix.submatrix_submatrix]
    rw [← hc]
    exact h.submatrix e
  · intro h
    rw [Matrix.reindex_apply]
    exact h.submatrix e.symm

/-- The trace transports through matrix reindexing by an equivalence. -/
theorem trace_reindex {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']
    (e : m ≃ m') (M : Matrix m m ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply]
  exact Fintype.sum_equiv e.symm (fun i => M (e.symm i) (e.symm i)) (fun i => M i i)
    (fun x => rfl)

/-- **Bridge to the frozen density-operator vocabulary.**  After the
`Fin d × Fin d ≃ Fin (d*d)` reindexing (`finProdFinEquiv`), the Werner state
is a legal density operator in the frozen sense (`IsDensityOperator` on
`Operator (d*d) = Matrix (Fin (d*d)) (Fin (d*d)) ℂ`).  This closes the
relabeling-bridge residual of the first step: the density statement is
now available in the frozen index shape, not only on `Fin d × Fin d`. -/
theorem werner_isDensityOperator_flat {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (wernerState d α)) :=
  ⟨(posSemidef_reindex _).mpr (werner_state_density hd hα0 hα1).1,
    by rw [trace_reindex]; exact (werner_state_density hd hα0 hα1).2⟩

/-! ### Achiever closure: the seventh Frobenius square and the packaged value -/

/-- **The seventh Frobenius square of the achiever.**  The achiever `C*`
carries the value `1` at exactly the two anchored diagonal positions
`(a,a,a)` and `(a,a,b)`, so its Frobenius square is `2`.  Together with the
six `frobSq_ptrace*_achiever` lemmas above this completes the achiever-side
value table consumed by the packaged theorem `qForm_achiever`. -/
theorem frobSq_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (achieverC d a b) = 2 := by
  have hterm : ∀ r : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
      star (achieverC d a b r.1 r.2) * achieverC d a b r.1 r.2
        = propIndicator (r.1.1 = a) * propIndicator (r.2.1 = a)
            * propIndicator (r.1.2.1 = a) * propIndicator (r.2.2.1 = a)
            * propIndicator (r.1.2.2 = r.2.2.2) * propIndicator (r.2.2.2 = a ∨ r.2.2.2 = b) := by
    intro r
    rw [achieverC_apply, propIndicator_mul, propIndicator_mul, propIndicator_mul,
      propIndicator_mul, propIndicator_mul, star_propIndicator, propIndicator_mul_self,
      ← propIndicator_mul, ← propIndicator_mul, ← propIndicator_mul,
      ← propIndicator_mul, ← propIndicator_mul]
  have hreg : ∀ u₁ u₂ u₃ v₁ v₂ v₃ : Fin d,
      propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a)
          * propIndicator (u₃ = v₃) * propIndicator (v₃ = a ∨ v₃ = b)
      = (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a))
          * (propIndicator (u₃ = v₃) * propIndicator (v₃ = a ∨ v₃ = b)) := by
    intro u₁ u₂ u₃ v₁ v₂ v₃
    ring
  have hv3 : ∀ u₁ u₂ u₃ v₁ v₂ : Fin d,
      ∑ v₃ : Fin d, (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a))
          * (propIndicator (u₃ = v₃) * propIndicator (v₃ = a ∨ v₃ = b))
      = (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b) := by
    intro u₁ u₂ u₃ v₁ v₂
    rw [← Finset.mul_sum, sum_indicator_diag]
  have hv2 : ∀ u₁ u₂ u₃ v₁ : Fin d,
      ∑ v₂ : Fin d, (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b)
      = (propIndicator (u₁ = a) * propIndicator (v₁ = a) * propIndicator (u₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b) := by
    intro u₁ u₂ u₃ v₁
    have hr : ∀ v₂ : Fin d, (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a) * propIndicator (v₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b)
        = (propIndicator (u₁ = a) * propIndicator (v₁ = a) * propIndicator (u₂ = a)
          * propIndicator (u₃ = a ∨ u₃ = b)) * propIndicator (v₂ = a) := by
      intro v₂
      ring
    rw [Finset.sum_congr rfl (fun v₂ _ => hr v₂), ← Finset.mul_sum, sum_propIndicator_eq,
      mul_one]
  have hv1 : ∀ u₁ u₂ u₃ : Fin d,
      ∑ v₁ : Fin d, (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a)) * propIndicator (u₃ = a ∨ u₃ = b)
      = (propIndicator (u₁ = a) * propIndicator (u₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b) := by
    intro u₁ u₂ u₃
    have hr : ∀ v₁ : Fin d, (propIndicator (u₁ = a) * propIndicator (v₁ = a)
          * propIndicator (u₂ = a)) * propIndicator (u₃ = a ∨ u₃ = b)
        = (propIndicator (u₁ = a) * propIndicator (u₂ = a)
          * propIndicator (u₃ = a ∨ u₃ = b)) * propIndicator (v₁ = a) := by
      intro v₁
      ring
    rw [Finset.sum_congr rfl (fun v₁ _ => hr v₁), ← Finset.mul_sum, sum_propIndicator_eq,
      mul_one]
  have hu3 : ∀ u₁ u₂ : Fin d,
      ∑ u₃ : Fin d, (propIndicator (u₁ = a) * propIndicator (u₂ = a))
          * propIndicator (u₃ = a ∨ u₃ = b)
      = (propIndicator (u₁ = a) * propIndicator (u₂ = a)) * ((2 : ℂ)) := by
    intro u₁ u₂
    rw [← Finset.mul_sum, sum_propIndicator_two a b hab]
  have hu2 : ∀ u₁ : Fin d,
      ∑ u₂ : Fin d, (propIndicator (u₁ = a) * propIndicator (u₂ = a)) * ((2 : ℂ))
      = propIndicator (u₁ = a) * ((2 : ℂ)) := by
    intro u₁
    have hr : ∀ u₂ : Fin d, (propIndicator (u₁ = a) * propIndicator (u₂ = a)) * ((2 : ℂ))
        = (propIndicator (u₁ = a) * ((2 : ℂ))) * propIndicator (u₂ = a) := by
      intro u₂
      ring
    rw [Finset.sum_congr rfl (fun u₂ _ => hr u₂), ← Finset.mul_sum, sum_propIndicator_eq,
      mul_one]
  have hu1 : ∑ u₁ : Fin d, propIndicator (u₁ = a) * ((2 : ℂ)) = ((2 : ℂ)) := by
    rw [← Finset.sum_mul, sum_propIndicator_eq, one_mul]
  show ∑ r : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
      star (achieverC d a b r.1 r.2) * achieverC d a b r.1 r.2 = 2
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
      Finset.sum_congr rfl (fun u₃ _ => Finset.sum_congr rfl (fun v₁ _ =>
      Finset.sum_congr rfl (fun v₂ _ => Finset.sum_congr rfl (fun v₃ _ =>
      hreg u₁ u₂ u₃ v₁ v₂ v₃))))))]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
      Finset.sum_congr rfl (fun u₃ _ => Finset.sum_congr rfl (fun v₁ _ =>
      Finset.sum_congr rfl (fun v₂ _ => hv3 u₁ u₂ u₃ v₁ v₂)))))]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
      Finset.sum_congr rfl (fun u₃ _ => Finset.sum_congr rfl (fun v₁ _ =>
      hv2 u₁ u₂ u₃ v₁))))]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
      Finset.sum_congr rfl (fun u₃ _ => hv1 u₁ u₂ u₃)))]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hu3 u₁ u₂))]
  rw [Finset.sum_congr rfl (fun u₁ _ => hu2 u₁)]
  exact hu1

/-- **The packaged achiever value.**  The three-copy quadratic form on the
achiever `C* = E₁₁ ⊗ E₁₁ ⊗ (E₁₁ + E₂₂)` (anchor form `achieverC d a b`)
evaluates to `2·(1 − 2α)(1 − α)²`: the achiever exactly hits the problem's
`d = 3` sharp curve `(1 − 2α)(1 − α)²` at its Frobenius scale `‖C*‖²_F = 2`
(the normalized reading is `qForm_achiever_sharp`).  This is the
achiever-side core of the candidate-minimizer certificate for the
three-copy lower bound. -/
theorem qForm_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) (α : ℝ) :
    qForm d α (achieverC d a b)
      = ((2 : ℂ)) * (1 - 2 * (((α : ℝ)) : ℂ)) * (1 - (((α : ℝ)) : ℂ))^2 := by
  have h123 : star (ptrace123 d (achieverC d a b)) * ptrace123 d (achieverC d a b) = 4 := by
    rw [ptrace123_achiever d a b hab, star_two]
    norm_num
  simp only [qForm]
  rw [frobSq_achiever d a b hab, frobSq_ptrace1_achiever d a b hab,
    frobSq_ptrace2_achiever d a b hab, frobSq_ptrace3_achiever d a b hab,
    frobSq_ptrace12_achiever d a b hab, frobSq_ptrace13_achiever d a b hab,
    frobSq_ptrace23_achiever d a b hab, h123, ofReal_neg_pow_one,
    ofReal_neg_pow_two, ofReal_neg_pow_three]
  ring

/-- **Normalized reading of the achiever value.**  `q_α(C*)` equals the
sharp curve `(1 − 2α)(1 − α)²` times the achiever's own Frobenius square
(`2`, by `frobSq_achiever`): under the problem's unit-Frobenius normalization
the achiever hits the `d = 3` sharp curve exactly. -/
theorem qForm_achiever_sharp (d : ℕ) (a b : Fin d) (hab : a ≠ b) (α : ℝ) :
    qForm d α (achieverC d a b)
      = (1 - 2 * (((α : ℝ)) : ℂ)) * (1 - (((α : ℝ)) : ℂ))^2 * frobSq (achieverC d a b) := by
  rw [qForm_achiever d a b hab, frobSq_achiever d a b hab]
  ring

/-! ### Product factorization on Kronecker products (side line) -/

/-- Two-site Kronecker product of single-site matrices:
`(c₁ ⊗ c₂)[(x,y),(x',y')] = c₁[x,x']·c₂[y,y']`.  The index types are
parameters so that right-associated three-site products typecheck. -/
def kron2 {m n : Type*} [Fintype m] [Fintype n] (c₁ : Matrix m m ℂ)
    (c₂ : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun p q => c₁ p.1 q.1 * c₂ p.2 q.2

theorem kron2_apply {m n : Type*} [Fintype m] [Fintype n] (c₁ : Matrix m m ℂ)
    (c₂ : Matrix n n ℂ) (p q : m × n) :
    kron2 c₁ c₂ p q = c₁ p.1 q.1 * c₂ p.2 q.2 := rfl

/-- Three-site Kronecker product:
`(c₁ ⊗ c₂ ⊗ c₃)[(u₁,u₂,u₃),(v₁,v₂,v₃)] = c₁[u₁,v₁]·c₂[u₂,v₂]·c₃[u₃,v₃]`. -/
def kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ :=
  Matrix.of fun p q => c₁ p.1 q.1 * c₂ p.2.1 q.2.1 * c₃ p.2.2 q.2.2

theorem kron3_apply (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin d × Fin d × Fin d) :
    kron3 d c₁ c₂ c₃ p q = c₁ p.1 q.1 * c₂ p.2.1 q.2.1 * c₃ p.2.2 q.2.2 := rfl

/-- The three-site Kronecker product is the two-site one, associated to the
right (site 1 against the sites-2,3 product). -/
theorem kron3_eq (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    kron3 d c₁ c₂ c₃ = kron2 c₁ (kron2 c₂ c₃) := by
  ext p q
  rw [kron3_apply, kron2_apply, kron2_apply, mul_assoc]

private theorem trace_eq_sum {d : ℕ} (c : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace c = ∑ x : Fin d, c x x := by
  simp only [Matrix.trace, Matrix.diag_apply]

/-- Separation of a four-fold sum of products of independent factors. -/
private theorem sum_separate4 {m n : Type*} [Fintype m] [Fintype n]
    (F : m → m → ℂ) (G : n → n → ℂ) :
    ∑ x : m, ∑ y : n, ∑ x' : m, ∑ y' : n, F x x' * G y y'
      = (∑ x : m, ∑ x' : m, F x x') * (∑ y : n, ∑ y' : n, G y y') := by
  have hy' : ∀ x : m, ∀ y : n, ∀ x' : m, ∑ y' : n, F x x' * G y y'
      = F x x' * ∑ y' : n, G y y' := by
    intro x y x'
    rw [← Finset.mul_sum]
  have hx' : ∀ x : m, ∀ y : n, ∑ x' : m, F x x' * ∑ y' : n, G y y'
      = (∑ x' : m, F x x') * ∑ y' : n, G y y' := by
    intro x y
    rw [← Finset.sum_mul]
  have hy : ∀ x : m, ∑ y : n, (∑ x' : m, F x x') * ∑ y' : n, G y y'
      = (∑ x' : m, F x x') * ∑ y : n, ∑ y' : n, G y y' := by
    intro x
    rw [← Finset.mul_sum]
  have hx : ∑ x : m, (∑ x' : m, F x x') * (∑ y : n, ∑ y' : n, G y y')
      = (∑ x : m, ∑ x' : m, F x x') * (∑ y : n, ∑ y' : n, G y y') := by
    rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun x' _ => hy' x y x'))),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hx' x y)),
    Finset.sum_congr rfl (fun x _ => hy x),
    hx]

/-- The Frobenius square multiplies over the two-site Kronecker product. -/
theorem frobSq_kron2 {m n : Type*} [Fintype m] [Fintype n]
    (c₁ : Matrix m m ℂ) (c₂ : Matrix n n ℂ) :
    frobSq (kron2 c₁ c₂) = frobSq c₁ * frobSq c₂ := by
  have hterm : ∀ r : (m × n) × (m × n),
      star (kron2 c₁ c₂ r.1 r.2) * kron2 c₁ c₂ r.1 r.2
        = (star (c₁ r.1.1 r.2.1) * c₁ r.1.1 r.2.1)
          * (star (c₂ r.1.2 r.2.2) * c₂ r.1.2 r.2.2) := by
    intro r
    rw [kron2_apply, star_mul]
    ring
  show ∑ r : (m × n) × (m × n),
      star (kron2 c₁ c₂ r.1 r.2) * kron2 c₁ c₂ r.1 r.2 = frobSq c₁ * frobSq c₂
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [frobSq, Fintype.sum_prod_type]
  rw [sum_separate4]

/-- The Frobenius square multiplies over the three-site Kronecker product. -/
theorem frobSq_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    frobSq (kron3 d c₁ c₂ c₃) = frobSq c₁ * frobSq c₂ * frobSq c₃ := by
  rw [kron3_eq, frobSq_kron2, frobSq_kron2]
  ring

theorem ptrace1_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace1 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₁) • kron2 c₂ c₃ := by
  ext p q
  have hterm : ∀ x : Fin d, kron3 d c₁ c₂ c₃ (x, p.1, p.2) (x, q.1, q.2)
      = c₁ x x * (c₂ p.1 q.1 * c₃ p.2 q.2) := by
    intro x
    rw [kron3_apply]
    ring
  show ∑ x : Fin d, kron3 d c₁ c₂ c₃ (x, p.1, p.2) (x, q.1, q.2)
      = Matrix.trace c₁ * (c₂ p.1 q.1 * c₃ p.2 q.2)
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, trace_eq_sum]

theorem ptrace2_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace2 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₂) • kron2 c₁ c₃ := by
  ext p q
  have hterm : ∀ x : Fin d, kron3 d c₁ c₂ c₃ (p.1, x, p.2) (q.1, x, q.2)
      = c₂ x x * (c₁ p.1 q.1 * c₃ p.2 q.2) := by
    intro x
    rw [kron3_apply]
    ring
  show ∑ x : Fin d, kron3 d c₁ c₂ c₃ (p.1, x, p.2) (q.1, x, q.2)
      = Matrix.trace c₂ * (c₁ p.1 q.1 * c₃ p.2 q.2)
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, trace_eq_sum]

theorem ptrace3_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace3 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₃) • kron2 c₁ c₂ := by
  ext p q
  have hterm : ∀ x : Fin d, kron3 d c₁ c₂ c₃ (p.1, p.2, x) (q.1, q.2, x)
      = c₃ x x * (c₁ p.1 q.1 * c₂ p.2 q.2) := by
    intro x
    rw [kron3_apply]
    ring
  show ∑ x : Fin d, kron3 d c₁ c₂ c₃ (p.1, p.2, x) (q.1, q.2, x)
      = Matrix.trace c₃ * (c₁ p.1 q.1 * c₂ p.2 q.2)
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, trace_eq_sum]

theorem ptrace12_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace12 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₁ * Matrix.trace c₂) • c₃ := by
  ext i j
  have hterm : ∀ x y : Fin d, kron3 d c₁ c₂ c₃ (x, y, i) (x, y, j)
      = (c₁ x x * c₂ y y) * c₃ i j := by
    intro x y
    rw [kron3_apply]
  have hy : ∀ x : Fin d, ∑ y : Fin d, (c₁ x x * c₂ y y) * c₃ i j
      = c₁ x x * ((∑ y : Fin d, c₂ y y) * c₃ i j) := by
    intro x
    have hr : ∀ y : Fin d, (c₁ x x * c₂ y y) * c₃ i j
        = c₁ x x * (c₂ y y * c₃ i j) := by
      intro y
      ring
    rw [Finset.sum_congr rfl (fun y _ => hr y), ← Finset.mul_sum, ← Finset.sum_mul]
  have hx : ∑ x : Fin d, c₁ x x * ((∑ y : Fin d, c₂ y y) * c₃ i j)
      = Matrix.trace c₁ * Matrix.trace c₂ * c₃ i j := by
    rw [← Finset.sum_mul, ← trace_eq_sum, ← trace_eq_sum]
    ring
  show ∑ x : Fin d, ∑ y : Fin d, kron3 d c₁ c₂ c₃ (x, y, i) (x, y, j)
      = Matrix.trace c₁ * Matrix.trace c₂ * c₃ i j
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y)),
    Finset.sum_congr rfl (fun x _ => hy x), hx]

theorem ptrace13_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace13 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₁ * Matrix.trace c₃) • c₂ := by
  ext i j
  have hterm : ∀ x z : Fin d, kron3 d c₁ c₂ c₃ (x, i, z) (x, j, z)
      = (c₁ x x * c₃ z z) * c₂ i j := by
    intro x z
    rw [kron3_apply]
    ring
  have hz : ∀ x : Fin d, ∑ z : Fin d, (c₁ x x * c₃ z z) * c₂ i j
      = c₁ x x * ((∑ z : Fin d, c₃ z z) * c₂ i j) := by
    intro x
    have hr : ∀ z : Fin d, (c₁ x x * c₃ z z) * c₂ i j
        = c₁ x x * (c₃ z z * c₂ i j) := by
      intro z
      ring
    rw [Finset.sum_congr rfl (fun z _ => hr z), ← Finset.mul_sum, ← Finset.sum_mul]
  have hx : ∑ x : Fin d, c₁ x x * ((∑ z : Fin d, c₃ z z) * c₂ i j)
      = Matrix.trace c₁ * Matrix.trace c₃ * c₂ i j := by
    rw [← Finset.sum_mul, ← trace_eq_sum, ← trace_eq_sum]
    ring
  show ∑ x : Fin d, ∑ z : Fin d, kron3 d c₁ c₂ c₃ (x, i, z) (x, j, z)
      = Matrix.trace c₁ * Matrix.trace c₃ * c₂ i j
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => hterm x z)),
    Finset.sum_congr rfl (fun x _ => hz x), hx]

theorem ptrace23_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace23 d (kron3 d c₁ c₂ c₃) = (Matrix.trace c₂ * Matrix.trace c₃) • c₁ := by
  ext i j
  have hterm : ∀ y z : Fin d, kron3 d c₁ c₂ c₃ (i, y, z) (j, y, z)
      = (c₂ y y * c₃ z z) * c₁ i j := by
    intro y z
    rw [kron3_apply]
    ring
  have hz : ∀ y : Fin d, ∑ z : Fin d, (c₂ y y * c₃ z z) * c₁ i j
      = c₂ y y * ((∑ z : Fin d, c₃ z z) * c₁ i j) := by
    intro y
    have hr : ∀ z : Fin d, (c₂ y y * c₃ z z) * c₁ i j
        = c₂ y y * (c₃ z z * c₁ i j) := by
      intro z
      ring
    rw [Finset.sum_congr rfl (fun z _ => hr z), ← Finset.mul_sum, ← Finset.sum_mul]
  have hy : ∑ y : Fin d, c₂ y y * ((∑ z : Fin d, c₃ z z) * c₁ i j)
      = Matrix.trace c₂ * Matrix.trace c₃ * c₁ i j := by
    rw [← Finset.sum_mul, ← trace_eq_sum, ← trace_eq_sum]
    ring
  show ∑ y : Fin d, ∑ z : Fin d, kron3 d c₁ c₂ c₃ (i, y, z) (j, y, z)
      = Matrix.trace c₂ * Matrix.trace c₃ * c₁ i j
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => hterm y z)),
    Finset.sum_congr rfl (fun y _ => hz y), hy]

theorem ptrace123_kron3 (d : ℕ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    ptrace123 d (kron3 d c₁ c₂ c₃)
      = Matrix.trace c₁ * Matrix.trace c₂ * Matrix.trace c₃ := by
  have hterm : ∀ r : Fin d × Fin d × Fin d, kron3 d c₁ c₂ c₃ r r
      = (c₁ r.1 r.1 * c₂ r.2.1 r.2.1) * c₃ r.2.2 r.2.2 := by
    intro r
    rw [kron3_apply]
  have hu3 : ∀ u₁ u₂ : Fin d, ∑ u₃ : Fin d, (c₁ u₁ u₁ * c₂ u₂ u₂) * c₃ u₃ u₃
      = (c₁ u₁ u₁ * c₂ u₂ u₂) * ∑ u₃ : Fin d, c₃ u₃ u₃ := by
    intro u₁ u₂
    rw [← Finset.mul_sum]
  have hre : ∀ u₁ u₂ : Fin d, (c₁ u₁ u₁ * c₂ u₂ u₂) * ∑ u₃ : Fin d, c₃ u₃ u₃
      = c₁ u₁ u₁ * (c₂ u₂ u₂ * ∑ u₃ : Fin d, c₃ u₃ u₃) := by
    intro u₁ u₂
    ring
  have hu2 : ∀ u₁ : Fin d, ∑ u₂ : Fin d, c₁ u₁ u₁ * (c₂ u₂ u₂ * ∑ u₃ : Fin d, c₃ u₃ u₃)
      = c₁ u₁ u₁ * (∑ u₂ : Fin d, c₂ u₂ u₂ * ∑ u₃ : Fin d, c₃ u₃ u₃) := by
    intro u₁
    rw [← Finset.mul_sum]
  have hsum : ∑ u₁ : Fin d, c₁ u₁ u₁ * (∑ u₂ : Fin d, c₂ u₂ u₂ * ∑ u₃ : Fin d, c₃ u₃ u₃)
      = (∑ x : Fin d, c₁ x x) * ((∑ y : Fin d, c₂ y y) * ∑ z : Fin d, c₃ z z) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  show ∑ r : Fin d × Fin d × Fin d, kron3 d c₁ c₂ c₃ r r
      = Matrix.trace c₁ * Matrix.trace c₂ * Matrix.trace c₃
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp only [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hu3 u₁ u₂)),
    Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hre u₁ u₂)),
    Finset.sum_congr rfl (fun u₁ _ => hu2 u₁), hsum,
    trace_eq_sum, trace_eq_sum, trace_eq_sum]
  ring

/-- **Product factorization of the quadratic form.**  On Kronecker-product
operators the three-copy quadratic form factorizes into single-site
quadratic forms:
`q_α(c₁ ⊗ c₂ ⊗ c₃) = ∏ᵢ (‖cᵢ‖²_F − α·|tr cᵢ|²)`.
This reduces the lower-bound direction to single-site analysis (for a
rank-≤2 factor `|tr c|² ≤ 2‖c‖²_F` by Cauchy–Schwarz on the singular
values), the core route toward the problem's three-copy lower-bound
certificate; verified numerically over exact rationals in
the diagnostic script (check 4). -/
theorem qForm_kron3 (d : ℕ) (α : ℝ) (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    qForm d α (kron3 d c₁ c₂ c₃)
      = (frobSq c₁ - (((α : ℝ)) : ℂ) * (star (Matrix.trace c₁) * Matrix.trace c₁))
          * (frobSq c₂ - (((α : ℝ)) : ℂ) * (star (Matrix.trace c₂) * Matrix.trace c₂))
              * (frobSq c₃ - (((α : ℝ)) : ℂ)
                  * (star (Matrix.trace c₃) * Matrix.trace c₃)) := by
  have h1 : frobSq (ptrace1 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₁) * Matrix.trace c₁) * (frobSq c₂ * frobSq c₃) := by
    rw [ptrace1_kron3, frobSq_smul, frobSq_kron2]
  have h2 : frobSq (ptrace2 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₂) * Matrix.trace c₂) * (frobSq c₁ * frobSq c₃) := by
    rw [ptrace2_kron3, frobSq_smul, frobSq_kron2]
  have h3 : frobSq (ptrace3 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₃) * Matrix.trace c₃) * (frobSq c₁ * frobSq c₂) := by
    rw [ptrace3_kron3, frobSq_smul, frobSq_kron2]
  have h12 : frobSq (ptrace12 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₁) * Matrix.trace c₁)
          * (star (Matrix.trace c₂) * Matrix.trace c₂) * frobSq c₃ := by
    rw [ptrace12_kron3, frobSq_smul, star_mul]
    ring
  have h13 : frobSq (ptrace13 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₁) * Matrix.trace c₁)
          * (star (Matrix.trace c₃) * Matrix.trace c₃) * frobSq c₂ := by
    rw [ptrace13_kron3, frobSq_smul, star_mul]
    ring
  have h23 : frobSq (ptrace23 d (kron3 d c₁ c₂ c₃))
      = (star (Matrix.trace c₂) * Matrix.trace c₂)
          * (star (Matrix.trace c₃) * Matrix.trace c₃) * frobSq c₁ := by
    rw [ptrace23_kron3, frobSq_smul, star_mul]
    ring
  have h123 : star (ptrace123 d (kron3 d c₁ c₂ c₃)) * ptrace123 d (kron3 d c₁ c₂ c₃)
      = (star (Matrix.trace c₁) * Matrix.trace c₁)
          * (star (Matrix.trace c₂) * Matrix.trace c₂)
              * (star (Matrix.trace c₃) * Matrix.trace c₃) := by
    rw [ptrace123_kron3, star_mul, star_mul]
    ring
  simp only [qForm]
  rw [frobSq_kron3, h1, h2, h3, h12, h13, h23, h123,
    ofReal_neg_pow_one, ofReal_neg_pow_two, ofReal_neg_pow_three]
  ring

/-! ### Fourth block: rank-≤2 certificate chain, first bricks -/

/-- Real-valued shadow of `frobSq`: the Frobenius square is the cast of the
real sum of `Complex.normSq` entries.  All ordered reasoning on `frobSq` is
routed through this form. -/
private theorem frobSq_eq_ofReal {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    frobSq M = ((∑ p : m × n, Complex.normSq (M p.1 p.2) : ℝ) : ℂ) := by
  have h : ∀ p : m × n, star (M p.1 p.2) * M p.1 p.2
      = (((Complex.normSq (M p.1 p.2) : ℝ)) : ℂ) := by
    intro p
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  simp only [frobSq, h]
  rw [Complex.ofReal_sum]

/-- **Single-site Cauchy–Schwarz (real core).**  `normSq (tr c)` is bounded
by `(#site)·∑|c_ij|²`: view `tr c` as the inner product of the all-ones
vector with the diagonal of `c` in `EuclideanSpace ℂ n`, apply
Cauchy–Schwarz, then enlarge the diagonal sum to the full Frobenius sum. -/
private theorem normSq_trace_le {n : Type*} [Fintype n] (c : Matrix n n ℂ) :
    Complex.normSq (Matrix.trace c)
      ≤ (Fintype.card n : ℝ) * ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
  have hdiag : ∑ i : n, Complex.normSq (c i i)
      ≤ ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
    have hsingle : ∀ i : n, Complex.normSq (c i i)
        ≤ ∑ j : n, Complex.normSq (c i j) :=
      fun i => Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)
    calc ∑ i : n, Complex.normSq (c i i)
        ≤ ∑ i : n, ∑ j : n, Complex.normSq (c i j) :=
          Finset.sum_le_sum (fun i _ => hsingle i)
      _ = ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
          simp only [Fintype.sum_prod_type]
  have hxy : ⟪(WithLp.toLp 2 fun _ : n => (1 : ℂ) : EuclideanSpace ℂ n),
      (WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n)⟫_ℂ = Matrix.trace c := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    simp [Matrix.trace, Matrix.diag_apply]
  have hxx : ⟪(WithLp.toLp 2 fun _ : n => (1 : ℂ) : EuclideanSpace ℂ n),
      (WithLp.toLp 2 fun _ => (1 : ℂ) : EuclideanSpace ℂ n)⟫_ℂ
      = ((Fintype.card n : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    simp
  have hyy : ⟪(WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n),
      (WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n)⟫_ℂ
      = ((∑ i : n, Complex.normSq (c i i) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hsym : ‖⟪(WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n),
      (WithLp.toLp 2 fun _ => (1 : ℂ) : EuclideanSpace ℂ n)⟫_ℂ‖
      = ‖Matrix.trace c‖ := by
    rw [norm_inner_symm (𝕜 := ℂ)
        (WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n)
        (WithLp.toLp 2 fun _ => (1 : ℂ) : EuclideanSpace ℂ n), hxy]
  have hcs := inner_mul_inner_self_le (𝕜 := ℂ)
    (WithLp.toLp 2 fun _ : n => (1 : ℂ) : EuclideanSpace ℂ n)
    (WithLp.toLp 2 fun i => c i i : EuclideanSpace ℂ n)
  rw [hxy, hxx, hyy, hsym] at hcs
  rw [RCLike.re_eq_complex_re] at hcs
  simp only [Complex.ofReal_re] at hcs
  calc Complex.normSq (Matrix.trace c)
      = ‖Matrix.trace c‖ * ‖Matrix.trace c‖ := by
        rw [Complex.normSq_eq_norm_sq, pow_two]
    _ ≤ (Fintype.card n : ℝ) * ∑ i : n, Complex.normSq (c i i) := hcs
    _ ≤ (Fintype.card n : ℝ) * ∑ p : n × n, Complex.normSq (c p.1 p.2) :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (Fintype.card n))

/-- **Single-site Cauchy–Schwarz.**  For any square complex matrix,
`|tr c|² ≤ (#site)·‖c‖²_F`, with equality exactly at scalar multiples of the
identity (the all-ones vector is Cauchy–Schwarz-tight against `c ∝ 1`). -/
theorem absSq_trace_le_card {n : Type*} [Fintype n] (c : Matrix n n ℂ) :
    star (Matrix.trace c) * Matrix.trace c
      ≤ ((Fintype.card n : ℝ) : ℂ) * frobSq c := by
  have hL : star (Matrix.trace c) * Matrix.trace c
      = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, Complex.real_le_real]
  exact normSq_trace_le c

/-- The `d = 2` specialization of the single-site Cauchy–Schwarz inequality:
`|tr c|² ≤ 2‖c‖²_F` on qubit sites, tight exactly at `c ∝ 1` (the input of
the `(1−2α)` factor bound on the problem's parameter range). -/
theorem absSq_trace_le_two (c : Matrix (Fin 2) (Fin 2) ℂ) :
    star (Matrix.trace c) * Matrix.trace c ≤ (2 : ℂ) * frobSq c := by
  have h := absSq_trace_le_card c
  rw [show ((Fintype.card (Fin 2) : ℝ) : ℂ) = 2 from by norm_num] at h
  exact h

/-- **Single-site factor bound (real core).**  Over the real Frobenius
shadow, `‖c‖² − α|tr c|² ≥ (1−αd)‖c‖²` for every `α ≥ 0`; no smallness
hypothesis on `α` is needed at the factor level. -/
private theorem siteForm_real_ge (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (c : Matrix (Fin d) (Fin d) ℂ) :
    (1 - (d : ℝ) * α) * (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
      ≤ (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
          - α * Complex.normSq (Matrix.trace c) := by
  have hcard : (Fintype.card (Fin d) : ℝ) = (d : ℝ) := by simp
  have hTS : Complex.normSq (Matrix.trace c)
      ≤ (d : ℝ) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
    rw [← hcard]
    exact normSq_trace_le c
  have key : α * Complex.normSq (Matrix.trace c)
      ≤ (d : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
    calc α * Complex.normSq (Matrix.trace c)
        ≤ α * ((d : ℝ) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)) :=
          mul_le_mul_of_nonneg_left hTS hα0
      _ = (d : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
          ring
  have hexp : (1 - (d : ℝ) * α) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)
      = ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)
          - (d : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
    ring
  rw [hexp]
  linarith

/-- **Single-site factor lower bound.**  For every `α ≥ 0` the single-site
quadratic form of the product factorization obeys
`‖c‖²_F − α|tr c|² ≥ (1−αd)‖c‖²_F`.  This is the per-factor input of the
lower-bound assembly below; only the assembled product needs `αd ≤ 1`. -/
theorem siteForm_ge (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (c : Matrix (Fin d) (Fin d) ℂ) :
    ((1 - (d : ℝ) * α : ℝ) : ℂ) * frobSq c
      ≤ frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c) := by
  have hL : star (Matrix.trace c) * Matrix.trace c
      = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.real_le_real]
  exact siteForm_real_ge d hα0 c

/-- The diagonal carrier of the achiever: `1` exactly at the two anchored
diagonal positions `(a,a,a)` and `(a,a,b)`. -/
private def achieverDiag (d : ℕ) (a b : Fin d) :
    Fin d × Fin d × Fin d → ℂ :=
  fun p => if p = (a, a, a) ∨ p = (a, a, b) then (1 : ℂ) else 0

/-- The achiever is diagonal: its only nonzero entries are the two anchored
diagonal values.  This puts the rank certification within reach of
`Matrix.rank_diagonal`. -/
theorem achieverC_eq_diagonal (d : ℕ) (a b : Fin d) :
    achieverC d a b = Matrix.diagonal (achieverDiag d a b) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, achieverC_apply, achieverDiag]
    by_cases h1 : p.1 = a
    · by_cases h2 : p.2.1 = a
      · by_cases h34 : p.2.2 = a ∨ p.2.2 = b
        · rcases h34 with h3 | h3
          · rw [propIndicator_eq_one h1, propIndicator_eq_one h2,
              propIndicator_eq_one True.intro, propIndicator_eq_one (Or.inl h3),
              if_pos (Or.inl (Prod.ext_iff.mpr ⟨h1, Prod.ext_iff.mpr ⟨h2, h3⟩⟩))]
            norm_num
          · rw [propIndicator_eq_one h1, propIndicator_eq_one h2,
              propIndicator_eq_one True.intro, propIndicator_eq_one (Or.inr h3),
              if_pos (Or.inr (Prod.ext_iff.mpr ⟨h1, Prod.ext_iff.mpr ⟨h2, h3⟩⟩))]
            norm_num
        · rw [propIndicator_eq_zero h34,
            if_neg (by
              rintro (h | h)
              · exact h34 (Or.inl (by rw [h]))
              · exact h34 (Or.inr (by rw [h])))]
          simp
      · rw [propIndicator_eq_zero h2,
          if_neg (by rintro (h | h) <;> exact h2 (by rw [h]))]
        simp
    · rw [propIndicator_eq_zero h1,
        if_neg (by rintro (h | h) <;> exact h1 (by rw [h]))]
      simp
  · rw [Matrix.diagonal_apply, if_neg hpq, achieverC_apply]
    by_cases hp1 : p.1 = q.1
    · have hp2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext_iff.mpr ⟨hp1, h⟩)
      by_cases h5 : p.2.2 = q.2.2
      · have h41 : p.2.1 ≠ q.2.1 := fun h => hp2 (Prod.ext_iff.mpr ⟨h, h5⟩)
        by_cases h3 : p.2.1 = a
        · have h4 : ¬(q.2.1 = a) := fun h => h41 (h3.trans h.symm)
          rw [propIndicator_eq_zero h4]
          simp
        · rw [propIndicator_eq_zero h3]
          simp
      · rw [propIndicator_eq_zero h5]
        simp
    · by_cases h1 : p.1 = a
      · have h2 : ¬(q.1 = a) := fun h => hp1 (h1.trans h.symm)
        rw [propIndicator_eq_zero h2]
        simp
      · rw [propIndicator_eq_zero h1]
        simp

/-- **Rank certification of the achiever.**  `C*` has exactly rank two: the
diagonal carrier has its two nonzero entries at the two distinct anchored
positions, and the rank of a diagonal matrix counts them.  This certifies
that the achiever genuinely lives in the problem's rank-≤2 class. -/
theorem rank_achieverC (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    (achieverC d a b).rank = 2 := by
  rw [achieverC_eq_diagonal, Matrix.rank_diagonal]
  have hiff : ∀ p : Fin d × Fin d × Fin d,
      (achieverDiag d a b p ≠ 0)
        ↔ (p ∈ (insert (a, a, a) {(a, a, b)} :
            Finset (Fin d × Fin d × Fin d))) := by
    intro p
    by_cases h : p = (a, a, a) ∨ p = (a, a, b) <;> simp [h, achieverDiag]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_coe,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

/-- **Real product-assembly core.**  If `A ≥ 0` and each `A·aᵢ ≤ bᵢ` with
`aᵢ ≥ 0`, then `A³·a₁a₂a₃ ≤ b₁b₂b₃` (three nonnegative `mul_le_mul`
factors).  Stated in the exact shape produced by the cast normalization of
`qForm_kron3_ge` below. -/
private theorem cube_mul3_ge {A a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (hA : 0 ≤ A)
    (h1 : A * a₁ ≤ b₁) (h2 : A * a₂ ≤ b₂) (h3 : A * a₃ ≤ b₃)
    (hz1 : 0 ≤ a₁) (hz2 : 0 ≤ a₂) (hz3 : 0 ≤ a₃) :
    A ^ 3 * ((a₁ * a₂) * a₃) ≤ ((b₁ * b₂) * b₃) := by
  have hb1 : 0 ≤ b₁ := (mul_nonneg hA hz1).trans h1
  have hb2 : 0 ≤ b₂ := (mul_nonneg hA hz2).trans h2
  have e2 := mul_le_mul h1 h2 (mul_nonneg hA hz2) hb1
  have e3 := mul_le_mul e2 h3 (mul_nonneg hA hz3) (mul_nonneg hb1 hb2)
  calc A ^ 3 * ((a₁ * a₂) * a₃)
      = ((A * a₁) * (A * a₂)) * (A * a₃) := by ring
    _ ≤ ((b₁ * b₂) * b₃) := e3

/-- **Product-site lower-bound assembly.**  On Kronecker-product operators,
`q_α(c₁⊗c₂⊗c₃) ≥ (1−αd)³·∏ᵢ‖cᵢ‖²_F` under `0 ≤ α` and `αd ≤ 1`: each site
factor obeys the single-site bound `siteForm_ge`, all quantities involved
are then nonnegative, and the product of the three lower bounds is the
claimed cubic one.  The hypothesis `αd ≤ 1` is genuinely necessary — beyond
it the product direction flips (exact-rational flip witness: check 6 of
the diagnostic script, at `d = 3`, `α = 1/2`). -/
theorem qForm_kron3_ge (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hdα : (d : ℝ) * α ≤ 1)
    (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ) :
    (((1 - (d : ℝ) * α)^3 : ℝ) : ℂ) * (frobSq c₁ * frobSq c₂ * frobSq c₃)
      ≤ qForm d α (kron3 d c₁ c₂ c₃) := by
  have hA : 0 ≤ 1 - (d : ℝ) * α := sub_nonneg.mpr hdα
  have hF : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      0 ≤ ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) :=
    fun c => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have hf : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c)
        = ((((∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
              - α * Complex.normSq (Matrix.trace c)) : ℝ) : ℂ) := by
    intro c
    have hL : star (Matrix.trace c) * Matrix.trace c
        = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp
    rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [qForm_kron3, hf c₁, hf c₂, hf c₃, frobSq_eq_ofReal, frobSq_eq_ofReal,
    frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.real_le_real]
  exact cube_mul3_ge hA (siteForm_real_ge d hα0 c₁) (siteForm_real_ge d hα0 c₂)
    (siteForm_real_ge d hα0 c₃) (hF c₁) (hF c₂) (hF c₃)

/-- The `d = 2` reading of the product-site lower bound on the problem's
parameter range: for `0 ≤ α ≤ 1/2`,
`q_α(c₁⊗c₂⊗c₃) ≥ (1−2α)³·∏ᵢ‖cᵢ‖²_F` on qubit sites. -/
theorem qForm_kron3_ge_two {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c₁ c₂ c₃ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((1 - 2 * (((α : ℝ)) : ℂ))^3) * (frobSq c₁ * frobSq c₂ * frobSq c₃)
      ≤ qForm 2 α (kron3 2 c₁ c₂ c₃) := by
  have h := qForm_kron3_ge 2 hα0 (by push_cast; linarith) c₁ c₂ c₃
  push_cast at h
  exact h

/-! ### Fifth block: spectral rank CS and the sharp mixed-factor
assembly -/

/-- Entry-level bridge: the trace of `c†c` is the real Frobenius shadow of
`c`.  This is the Frobenius-side anchor of the spectral rank chain below. -/
private theorem trace_conjTranspose_mul_self_eq {n : Type*} [Fintype n]
    (c : Matrix n n ℂ) :
    (cᴴ * c).trace = ((∑ p : n × n, Complex.normSq (c p.1 p.2) : ℝ) : ℂ) := by
  have hterm : ∀ i : n, ((cᴴ * c) i i) = ((∑ k : n, Complex.normSq (c k i) : ℝ) : ℂ) := by
    intro i
    have h1 : (cᴴ * c) i i = ∑ k : n, star (c k i) * c k i := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  have hre : (∑ i : n, ∑ k : n, Complex.normSq (c k i) : ℝ)
      = ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
    calc (∑ i : n, ∑ k : n, Complex.normSq (c k i) : ℝ)
        = ∑ p : n × n, Complex.normSq (c p.2 p.1) := by rw [Fintype.sum_prod_type]
      _ = ∑ p : n × n, Complex.normSq (c p.1 p.2) :=
          Equiv.sum_comp (Equiv.prodComm n n) (fun p => Complex.normSq (c p.1 p.2))
  rw [show Matrix.trace (cᴴ * c) = ∑ i : n, (cᴴ * c) i i from by
      simp only [Matrix.trace, Matrix.diag_apply],
    Finset.sum_congr rfl (fun i _ => hterm i), ← Complex.ofReal_sum, hre]

/-- **Spectral rank Cauchy–Schwarz (real core).**  `normSq (tr c) ≤
r·∑|c_ij|²` for `rank c ≤ r`: the trace is bounded by the trace norm
(Physlib `abs_trace_le_traceNorm`), the trace norm is the sum of singular
values, Chebyshev squares the sum against the number of nonzero singular
values — which equals the rank through the Hermitian carrier `c†c`
(`rank_eq_card_non_zero_eigs`) — and the sum of squared singular values is
`tr(c†c)`, the Frobenius shadow (`trace_eq_sum_eigenvalues`). -/
private theorem normSq_trace_le_of_rank_le {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℕ} (c : Matrix n n ℂ) (hr : c.rank ≤ r) :
    Complex.normSq (Matrix.trace c)
      ≤ (r : ℝ) * ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
  have hM : c.conjTranspose * c.conjTransposeᴴ = cᴴ * c := by
    rw [Matrix.conjTranspose_conjTranspose]
  set hRaw : (c.conjTranspose * c.conjTransposeᴴ).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self c.conjTranspose
  have hsing : ∀ i, singularValues c i = Real.sqrt (hRaw.eigenvalues i) := fun _ => rfl
  have hnn : ∀ i, 0 ≤ hRaw.eigenvalues i :=
    fun i => Matrix.eigenvalues_self_mul_conjTranspose_nonneg c.conjTranspose i
  -- rank: #{i // eigenvalue ≠ 0} = rank c ≤ r
  have hrank : Fintype.card {i // hRaw.eigenvalues i ≠ 0} ≤ r := by
    have h1 := hRaw.rank_eq_card_non_zero_eigs
    have h2 : (c.conjTranspose * c.conjTransposeᴴ).rank = (cᴴ * c).rank := by rw [hM]
    rw [← h1, h2, Matrix.rank_conjTranspose_mul_self]
    exact hr
  -- trace bridge: sum of eigenvalues = Frobenius shadow
  have htr2 : (c.conjTranspose * c.conjTransposeᴴ).trace = (cᴴ * c).trace := by rw [hM]
  have hlam : ∑ i, hRaw.eigenvalues i = ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
    have h1 := hRaw.trace_eq_sum_eigenvalues
    rw [htr2, trace_conjTranspose_mul_self_eq] at h1
    have h1' : ((∑ p : n × n, Complex.normSq (c p.1 p.2) : ℝ) : ℂ)
        = ∑ i, ((hRaw.eigenvalues i : ℝ) : ℂ) := h1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, ← h1']
  -- squares of singular values are the eigenvalues
  have hsq : ∀ i, (singularValues c i) ^ 2 = hRaw.eigenvalues i := by
    intro i
    rw [hsing i, Real.sq_sqrt (hnn i)]
  -- support filter and count
  set s : Finset n := Finset.univ.filter (fun i => singularValues c i ≠ 0) with hs_def
  have hzero : ∀ i, i ∉ s → singularValues c i = 0 := by
    intro i hi
    exact not_not.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hsub : ∑ i ∈ s, singularValues c i = ∑ i, singularValues c i :=
    Finset.sum_subset (Finset.filter_subset (fun i => singularValues c i ≠ 0) Finset.univ)
      (fun i _ hi => hzero i hi)
  have hsub2 : ∑ i ∈ s, (singularValues c i) ^ 2 = ∑ i, (singularValues c i) ^ 2 :=
    Finset.sum_subset (Finset.filter_subset (fun i => singularValues c i ≠ 0) Finset.univ)
      (fun i _ hi => by simp [hzero i hi])
  have hcard : s.card ≤ r := by
    have hcs : s.card = Fintype.card {i // hRaw.eigenvalues i ≠ 0} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      rw [hs_def]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsing i, Real.sqrt_ne_zero (hnn i)]
    rw [hcs]
    exact hrank
  -- assembly
  have hmono : ‖Matrix.trace c‖ ^ 2 ≤ (Matrix.traceNorm c) ^ 2 := by
    nlinarith [Matrix.abs_trace_le_traceNorm c, Complex.norm_nonneg (Matrix.trace c),
      Matrix.traceNorm_nonneg c]
  have h4 : ∑ i ∈ s, (singularValues c i) ^ 2 = ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
    rw [hsub2, Finset.sum_congr rfl (fun i _ => hsq i), hlam]
  have h5 := _root_.sq_sum_le_card_mul_sum_sq (s := s) (f := singularValues c)
  rw [h4] at h5
  calc Complex.normSq (Matrix.trace c)
      = ‖Matrix.trace c‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
    _ ≤ (Matrix.traceNorm c) ^ 2 := hmono
    _ = (∑ i, singularValues c i) ^ 2 := by rw [Matrix.traceNorm_eq_sum_singularValues]
    _ = (∑ i ∈ s, singularValues c i) ^ 2 := by rw [hsub]
    _ ≤ ((s.card : ℕ) : ℝ) * ∑ p : n × n, Complex.normSq (c p.1 p.2) := by
        exact mod_cast h5
    _ ≤ (r : ℝ) * ∑ p : n × n, Complex.normSq (c p.1 p.2) :=
        mul_le_mul_of_nonneg_right (mod_cast hcard)
          (Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _)

/-- **Spectral rank Cauchy–Schwarz.**  For a square complex matrix of rank
at most `r`, `|tr c|² ≤ r·‖c‖²_F` — the rank-sensitive sharpening of
`absSq_trace_le_card` (which pays the full ambient dimension `#site`).
The `r = 1` and `r = 2` readings are exactly the `(1−α)` and `(1−2α)`
factor types of the problem's sharp curve `(1−2α)(1−α)²`. -/
theorem absSq_trace_le_of_rank_le {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (c : Matrix n n ℂ) (hr : c.rank ≤ r) :
    star (Matrix.trace c) * Matrix.trace c ≤ ((r : ℝ) : ℂ) * frobSq c := by
  have hL : star (Matrix.trace c) * Matrix.trace c
      = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, Complex.real_le_real]
  exact normSq_trace_le_of_rank_le c hr

/-- The `rank ≤ 1` reading of the spectral rank Cauchy–Schwarz inequality:
`|tr c|² ≤ ‖c‖²_F` on rank-one sites — the `(1−α)` factor of the problem's
sharp curve. -/
theorem absSq_trace_le_one_of_rank {n : Type*} [Fintype n] [DecidableEq n]
    {c : Matrix n n ℂ} (hr : c.rank ≤ 1) :
    star (Matrix.trace c) * Matrix.trace c ≤ frobSq c := by
  have h := absSq_trace_le_of_rank_le c hr
  push_cast at h
  rwa [one_mul] at h

/-- The `rank ≤ 2` reading of the spectral rank Cauchy–Schwarz inequality:
`|tr c|² ≤ 2‖c‖²_F` on rank-two sites of arbitrary ambient dimension —
the `(1−2α)` factor of the problem's sharp curve, now dimension-free (the
round-4 `absSq_trace_le_two` needed the ambient dimension to be `2`). -/
theorem absSq_trace_le_two_of_rank {n : Type*} [Fintype n] [DecidableEq n]
    {c : Matrix n n ℂ} (hr : c.rank ≤ 2) :
    star (Matrix.trace c) * Matrix.trace c ≤ 2 * frobSq c := by
  have h := absSq_trace_le_of_rank_le c hr
  push_cast at h
  exact h

/-- **Single-site rank factor bound (real core).**  Over the real Frobenius
shadow, `‖c‖² − α|tr c|² ≥ (1−αk)‖c‖²` for every `α ≥ 0` and `rank c ≤ k`;
no smallness hypothesis on `α` is needed at the factor level. -/
private theorem siteForm_rank_real_ge {d : ℕ} {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (c : Matrix (Fin d) (Fin d) ℂ) (hr : c.rank ≤ k) :
    (1 - (k : ℝ) * α) * (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
      ≤ (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
          - α * Complex.normSq (Matrix.trace c) := by
  have hTS : Complex.normSq (Matrix.trace c)
      ≤ (k : ℝ) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) :=
    normSq_trace_le_of_rank_le c hr
  have key : α * Complex.normSq (Matrix.trace c)
      ≤ (k : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
    calc α * Complex.normSq (Matrix.trace c)
        ≤ α * ((k : ℝ) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)) :=
          mul_le_mul_of_nonneg_left hTS hα0
      _ = (k : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
          ring
  have hexp : (1 - (k : ℝ) * α) * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)
      = ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2)
          - (k : ℝ) * α * ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) := by
    ring
  rw [hexp]
  linarith

/-- **Single-site rank factor bound.**  For every `α ≥ 0` and `rank c ≤ k`
the single-site quadratic form of the product factorization obeys
`‖c‖²_F − α|tr c|² ≥ (1−αk)‖c‖²_F`.  This is the rank-refined input of the
sharp mixed-factor assembly below; only the assembled product needs
`αk ≤ 1`. -/
theorem siteForm_rank_ge {d : ℕ} {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (c : Matrix (Fin d) (Fin d) ℂ) (hr : c.rank ≤ k) :
    ((1 - (k : ℝ) * α : ℝ) : ℂ) * frobSq c
      ≤ frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c) := by
  have hL : star (Matrix.trace c) * Matrix.trace c
      = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.real_le_real]
  exact siteForm_rank_real_ge hα0 c hr

/-- **Mixed triple product core.**  If `0 ≤ aᵢ ≤ bᵢ` for `i = 1,2,3` then
`a₁a₂a₃ ≤ b₁b₂b₃` (three nonneg `mul_le_mul` factors). -/
private theorem triple_mul_ge {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (hz1 : 0 ≤ a₁) (hz2 : 0 ≤ a₂) (hz3 : 0 ≤ a₃)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) :
    (a₁ * a₂) * a₃ ≤ (b₁ * b₂) * b₃ := by
  have hb1 : 0 ≤ b₁ := hz1.trans h1
  have hb2 : 0 ≤ b₂ := hz2.trans h2
  have e2 := mul_le_mul h1 h2 hz2 hb1
  exact mul_le_mul e2 h3 hz3 (mul_nonneg hb1 hb2)

/-- **Sharp mixed-factor assembly on product operators.**  For `0 ≤ α ≤ 1/2`
and product sites with `rank c₁ ≤ 1`, `rank c₂ ≤ 1`, `rank c₃ ≤ 2`,
`q_α(c₁⊗c₂⊗c₃) ≥ (1−2α)(1−α)²·∏ᵢ‖cᵢ‖²_F` — the problem's sharp constant,
dimension-free, on the product subfamily of the rank-≤2 class.  This is the
product shadow of the problem's main theorem: a Kronecker product has rank
`∏ᵢ rank cᵢ`, so within products the rank-≤2 constraint forces exactly the
`(1, 1, 2)` site-rank pattern carried as hypotheses here (one rank-two site
giving the `1−2α` factor, two rank-one sites giving `1−α` each), and the
achiever `C* = E₁₁⊗E₁₁⊗(E₁₁+E₂₂)` saturates the constant exactly
(`qForm_achiever_sharp`, numerics check 7), so the constant cannot be
improved on the product family.  The mixed bound strictly improves the
round-4 dimension bound `(1−αd)³` on `0 < α < 1/2` and, unlike it, survives
all the way to the problem's endpoint `α = 1/2`. -/
theorem qForm_kron3_ge_sharp (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c₁ c₂ c₃ : Matrix (Fin d) (Fin d) ℂ)
    (hr₁ : c₁.rank ≤ 1) (hr₂ : c₂.rank ≤ 1) (hr₃ : c₃.rank ≤ 2) :
    ((((1 - 2 * α) * (1 - α) ^ 2 : ℝ)) : ℂ) * (frobSq c₁ * frobSq c₂ * frobSq c₃)
      ≤ qForm d α (kron3 d c₁ c₂ c₃) := by
  have hf : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c)
        = ((((∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
              - α * Complex.normSq (Matrix.trace c)) : ℝ) : ℂ) := by
    intro c
    have hL : star (Matrix.trace c) * Matrix.trace c
        = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp
    rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hS : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      0 ≤ ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) :=
    fun c => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have b1 := siteForm_rank_real_ge hα0 c₁ hr₁
  have b2 := siteForm_rank_real_ge hα0 c₂ hr₂
  have b3 := siteForm_rank_real_ge hα0 c₃ hr₃
  push_cast at b1 b2 b3
  have hfin := triple_mul_ge (mul_nonneg (by linarith) (hS c₁))
    (mul_nonneg (by linarith) (hS c₂)) (mul_nonneg (by linarith) (hS c₃)) b1 b2 b3
  rw [qForm_kron3, hf c₁, hf c₂, hf c₃, frobSq_eq_ofReal, frobSq_eq_ofReal,
    frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.real_le_real]
  refine (le_of_eq ?_).trans hfin
  ring

end QuantumInformationStructures.WernerThreeCopyReconstruction
