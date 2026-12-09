module

public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.StateBridge
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-! Trace-norm and Loewner-order geometry for normalized state rays. -/

set_option autoImplicit false
set_option warningAsError true

open HermitianMat
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace StrongEntropyStateBridge

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The trace norm of a Hermitian matrix is the trace sum of its positive and negative parts. -/
theorem traceNorm_parts (X : HermitianMat I ℂ) :
    X.mat.traceNorm = X⁺.trace + X⁻.trace := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues X.H,
    posPart_eq_cfc_ite, negPart_eq_cfc_lt, trace_cfc_eq, trace_cfc_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ X.H.eigenvalues i
  · simp only [ite_eq_left hi, ite_eq_right (not_lt.mpr hi), add_zero]
    exact abs_of_nonneg hi
  · have hn := lt_of_not_ge hi
    simp only [ite_eq_right hi, ite_eq_left hn, zero_add]
    exact abs_of_neg hn

omit [DecidableEq J] in
/-- Positive trace-preserving maps contract the trace norm on Hermitian matrices. -/
private theorem traceNorm_le_of_trace_preserving
    (T : HermitianMat I ℂ → HermitianMat J ℂ)
    (hsub : ∀ X Y, T (X - Y) = T X - T Y)
    (hpos : ∀ X, 0 ≤ X → 0 ≤ T X) (htrace : ∀ X, (T X).trace = X.trace)
    (X : HermitianMat I ℂ) : (T X).mat.traceNorm ≤ X.mat.traceNorm := by
  have hA := (HermitianMat.zero_le_iff.mp (hpos X⁺ (posPart_nonneg X))).traceNorm_eq_trace
  have hB := (HermitianMat.zero_le_iff.mp (hpos X⁻ (negPart_nonneg X))).traceNorm_eq_trace
  have hreA : (T X⁺).mat.traceNorm = (T X⁺).trace := by
    have hr := congrArg Complex.re hA
    simpa [HermitianMat.trace_eq_re_trace] using hr
  have hreB : (T X⁻).mat.traceNorm = (T X⁻).trace := by
    have hr := congrArg Complex.re hB
    simpa [HermitianMat.trace_eq_re_trace] using hr
  nth_rw 1 [← posPart_add_negPart X]
  rw [hsub]
  have hh := Matrix.traceNorm_add_le (T X⁺).mat (-(T X⁻).mat)
  rw [Matrix.traceNorm_neg, hreA, hreB, htrace, htrace, ← traceNorm_parts X] at hh
  simpa [sub_eq_add_neg] using hh

/-- Partial trace over the first factor contracts the trace norm. -/
theorem traceNorm_traceLeft_le (X : HermitianMat (I × J) ℂ) :
    X.traceLeft.mat.traceNorm ≤ X.mat.traceNorm := by
  apply traceNorm_le_of_trace_preserving (T := fun Y => Y.traceLeft)
  · exact traceLeft_sub
  · intro Y hY
    exact zero_le_iff.mpr (zero_le_iff.mp hY).traceLeft
  · exact traceLeft_trace

/-- Partial trace over the last factor contracts the trace norm. -/
theorem traceNorm_traceRight_le (X : HermitianMat (I × J) ℂ) :
    X.traceRight.mat.traceNorm ≤ X.mat.traceNorm := by
  apply traceNorm_le_of_trace_preserving (T := fun Y => Y.traceRight)
  · exact traceRight_sub
  · intro Y hY
    exact zero_le_iff.mpr (zero_le_iff.mp hY).traceRight
  · exact traceRight_trace

/-- Relabelling a Hermitian matrix preserves its trace norm. -/
theorem traceNorm_reindex_eq (X : HermitianMat I ℂ) (e : I ≃ J) :
    (X.reindex e).mat.traceNorm = X.mat.traceNorm := by
  simp only [traceNorm_parts, posPart_eq_cfc_ite, negPart_eq_cfc_lt, cfc_reindex, trace_reindex]

/-- Operator norm is bounded by trace norm on a Hermitian matrix. -/
theorem opNorm_le_traceNorm (X : HermitianMat I ℂ) : ‖X.mat‖ ≤ X.mat.traceNorm := by
  rw [traceNorm_parts]
  have hnonneg (Y : HermitianMat I ℂ) (hY : 0 ≤ Y) : ‖Y.mat‖ ≤ Y.trace := by
    have htr : 0 ≤ Y.trace := trace_nonneg hY
    apply (CStarAlgebra.norm_le_iff_le_algebraMap Y.mat htr
      ((Matrix.nonneg_iff_posSemidef).mpr (zero_le_iff.mp hY))).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    exact_mod_cast le_trace_smul_one hY
  nth_rw 1 [← posPart_add_negPart X]
  exact (norm_sub_le _ _).trans (add_le_add (hnonneg _ (posPart_nonneg X))
    (hnonneg _ (negPart_nonneg X)))

omit [Fintype I] in
/-- Positive shifts of a positive floor remain positive definite. -/
theorem posDef_of_floor (X : HermitianMat I ℂ) {b : ℝ}
    (hb : 0 < b) (hX : b • (1 : HermitianMat I ℂ) ≤ X) : X.mat.PosDef := by
  apply posDef_of_posDef_le (A := b • (1 : HermitianMat I ℂ)) _ hX
  exact Matrix.PosDef.one.smul hb

/-- Partial trace of the first factor preserves any nonnegative spectral floor. -/
theorem floor_traceLeft [Nonempty I] (X : HermitianMat (I × J) ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hX : b • (1 : HermitianMat (I × J) ℂ) ≤ X) :
    b • (1 : HermitianMat J ℂ) ≤ X.traceLeft := by
  have hk : (1 : HermitianMat (I × J) ℂ) =
      (1 : HermitianMat I ℂ) ⊗ₖ (1 : HermitianMat J ℂ) := by
    apply HermitianMat.ext
    simp
  have ht := (zero_le_iff.mp (sub_nonneg.mpr hX)).traceLeft
  rw [← traceLeft_mat, ← zero_le_iff, traceLeft_sub, traceLeft_smul,
    sub_nonneg, hk, traceLeft_kron, trace_one, smul_smul] at ht
  exact (smul_le_smul_of_nonneg_right
    (le_mul_of_one_le_right hb (by exact_mod_cast Fintype.card_pos)) zero_le_one).trans ht

/-- Partial trace of the last factor preserves any nonnegative spectral floor. -/
theorem floor_traceRight [Nonempty J] (X : HermitianMat (I × J) ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hX : b • (1 : HermitianMat (I × J) ℂ) ≤ X) :
    b • (1 : HermitianMat I ℂ) ≤ X.traceRight := by
  have hk : (1 : HermitianMat (I × J) ℂ) =
      (1 : HermitianMat I ℂ) ⊗ₖ (1 : HermitianMat J ℂ) := by
    apply HermitianMat.ext
    simp
  have ht := (zero_le_iff.mp (sub_nonneg.mpr hX)).traceRight
  rw [← traceRight_mat, ← zero_le_iff, traceRight_sub, traceRight_smul,
    sub_nonneg, hk, traceRight_kron, trace_one, smul_smul] at ht
  exact (smul_le_smul_of_nonneg_right
    (le_mul_of_one_le_right hb (by exact_mod_cast Fintype.card_pos)) zero_le_one).trans ht

/-- Relabelling preserves lower spectral bounds. -/
theorem floor_reindex (X : HermitianMat I ℂ) (e : I ≃ J) {b : ℝ}
    (hX : b • (1 : HermitianMat I ℂ) ≤ X) :
    b • (1 : HermitianMat J ℂ) ≤ X.reindex e := by
  simpa only [reindex_smul, reindex_one] using (reindex_le_reindex_iff e _ _).mpr hX

/-- A small trace-norm perturbation of a floored Hermitian matrix still has a positive floor. -/
theorem affine_floor (P W : HermitianMat I ℂ) {b t : ℝ}
    (hP : (2 * b) • (1 : HermitianMat I ℂ) ≤ P)
    (hW : W.mat.traceNorm ≤ 1) (ht : |t| ≤ b) :
    b • (1 : HermitianMat I ℂ) ≤ P + t • W := by
  have hn : ‖(t • W).mat‖ ≤ b := by
    have hnorm : ‖W.mat‖ ≤ 1 := (opNorm_le_traceNorm W).trans hW
    change ‖(t : ℂ) • W.mat‖ ≤ b
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hnorm).trans ht
  have hlow : (-b) • (1 : HermitianMat I ℂ) ≤ t • W := by
    have hsa : IsSelfAdjoint (t • W).mat := (t • W).H
    have hlo := hsa.neg_algebraMap_norm_le_self (t • W).mat
    have ht' := (show -b ≤ -‖(t • W).mat‖ by linarith only [hn])
    have hsm := smul_le_smul_of_nonneg_right ht' (show (0 : HermitianMat I ℂ) ≤ 1 from zero_le_one)
    have hlo' : -‖(t • W).mat‖ • (1 : HermitianMat I ℂ) ≤ t • W := by
      rw [Algebra.algebraMap_eq_smul_one, ← neg_smul] at hlo
      exact hlo
    exact hsm.trans hlo'
  calc
    b • (1 : HermitianMat I ℂ) = (2 * b) • (1 : HermitianMat I ℂ) +
        (-b) • (1 : HermitianMat I ℂ) := by rw [← add_smul]; congr 1; ring
    _ ≤ P + t • W := add_le_add hP hlow

end
end StrongEntropyStateBridge
