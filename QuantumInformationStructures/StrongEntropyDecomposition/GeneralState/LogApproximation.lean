module

public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.StateBridge
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.ResolventExpansion
public import QuantumInfo.ForMathlib.HermitianMat.LogExp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Relate the finite-cutoff matrix logarithm to the relative-entropy resolvent integrand. -/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ComplexOrder
open HermitianMat

namespace StrongEntropyStateBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The integrands used by the spectral logarithm are continuous over positive finite cutoffs. -/
private theorem log_integrand_continuous (P : HermitianMat I ℂ) (hP : P.mat.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ContinuousOn (fun u : ℝ => (1 + u)⁻¹ • (1 : HermitianMat I ℂ) - (P + u • 1)⁻¹)
      (uIcc (0 : ℝ) T) := by
  rw [uIcc_of_le hT]
  apply ContinuousOn.sub
  · refine ((continuousOn_const.add continuous_id.continuousOn).inv₀ ?_).smul
      continuousOn_const
    intro u hu
    exact (add_pos_of_pos_of_nonneg zero_lt_one hu.1).ne'
  · have hmat :
        ContinuousOn (fun u : ℝ => (P.mat + u • (1 : Matrix I I ℂ))⁻¹) (Icc 0 T) := by
      have hAff : Continuous (fun u : ℝ => P.mat + u • (1 : Matrix I I ℂ)) := by fun_prop
      have hDet : ContinuousOn (fun u : ℝ => (P.mat + u • (1 : Matrix I I ℂ)).det)
          (Icc 0 T) := hAff.matrix_det.continuousOn
      have hAdj : ContinuousOn (fun u : ℝ => (P.mat + u • (1 : Matrix I I ℂ)).adjugate)
          (Icc 0 T) := hAff.matrix_adjugate.continuousOn
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      have hh : ∀ u ∈ Icc (0 : ℝ) T, (P.mat + u • (1 : Matrix I I ℂ)).det ≠ 0 := by
        intro u hu
        have hU : (P.mat + u • (1 : Matrix I I ℂ)).PosDef :=
          hP.add_posSemidef (Matrix.PosSemidef.one.smul hu.1)
        exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hU.isUnit).ne_zero
      exact (hDet.inv₀ hh).smul hAdj
    rw [continuousOn_iff_continuous_domRestrict] at hmat ⊢
    exact continuous_induced_rng.mpr hmat

/-- The finite-cutoff trace-log divergence is the integral of the shifted inverse difference. -/
theorem logApprox_divergence_eq (Q P : HermitianMat I ℂ)
    (hQ : Q.mat.PosDef) (hP : P.mat.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ⟪Q, Q.logApprox T - P.logApprox T⟫_ℝ =
      ∫ u in (0 : ℝ)..T, ⟪Q, (P + u • 1)⁻¹ - (Q + u • 1)⁻¹⟫_ℝ := by
  let L : HermitianMat I ℂ →L[ℝ] ℝ :=
    ⟨HermitianMat.innerₗ Q, inner_bilinForm_Continuous Q⟩
  let X := fun (K : HermitianMat I ℂ) (u : ℝ) =>
    (1 + u)⁻¹ • (1 : HermitianMat I ℂ) - (K + u • 1)⁻¹
  have hqi := (log_integrand_continuous Q hQ hT).intervalIntegrable (μ := volume)
  have hpi := (log_integrand_continuous P hP hT).intervalIntegrable (μ := volume)
  change L ((∫ u in (0 : ℝ)..T, X Q u) - ∫ u in (0 : ℝ)..T, X P u) = _
  rw [← intervalIntegral.integral_sub hqi hpi]
  refine (L.intervalIntegral_comp_comm (hqi.sub hpi)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  change ⟪Q, X Q u - X P u⟫_ℝ = _
  congr 1
  dsimp only [X]
  abel

/-- The finite-cutoff divergence converges to the actual trace-log divergence for
positive definite matrices. -/
theorem tendsto_logApprox_divergence (Q P : HermitianMat I ℂ)
    (hQ : Q.mat.PosDef) (hP : P.mat.PosDef) :
    Tendsto (fun T : ℝ => ⟪Q, Q.logApprox T - P.logApprox T⟫_ℝ)
      atTop (𝓝 ⟪Q, Q.log - P.log⟫_ℝ) := by
  exact (inner_bilinForm_Continuous Q).continuousAt.tendsto.comp
    ((tendsto_logApprox hQ).sub (tendsto_logApprox hP))

section OperatorNorm

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The shifted inverse with a real scalar shift. -/
def resolvent (P : Matrix I I ℂ) (u : ℝ) : Matrix I I ℂ :=
  (P + u • (1 : Matrix I I ℂ))⁻¹

/-- The resolvent derivative along the real shift is minus its square. -/
theorem hasDerivAt_resolvent (P : Matrix I I ℂ) (u : ℝ) (h : IsUnit (P + u • 1)) :
    HasDerivAt (resolvent P) (-(resolvent P u)^2) u := by
  let : NormedSpace ℝ (Matrix I I ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix I I ℂ)
  let U := h.unit
  have hU : (U : Matrix I I ℂ) = P + u • 1 := h.unit_spec
  have hInv : (↑U⁻¹ : Matrix I I ℂ) = resolvent P u := by
    simp only [resolvent, ← hU]
    exact (Matrix.inv_eq_right_inv U.mul_inv).symm
  have hh := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hh
  have hAff : HasDerivAt (fun x : ℝ => P + x • (1 : Matrix I I ℂ)) 1 u := by
    simpa using ((hasDerivAt_id u).smul_const (1 : Matrix I I ℂ)).const_add P
  have hd := hh.comp_hasDerivAt u hAff
  change HasDerivAt (fun x : ℝ => Ring.inverse (P + x • 1)) _ u at hd
  rw [show (Ring.inverse : Matrix I I ℂ → Matrix I I ℂ) = Inv.inv by
    funext A
    exact (Matrix.nonsing_inv_eq_ringInverse A).symm] at hd
  change HasDerivAt (fun x : ℝ => (P + x • 1)⁻¹) (-(resolvent P u)^2) u
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    hInv, Matrix.mul_one, pow_two] using hd

/-- The resolvent exists along a nonnegative real shift of a positive matrix. -/
theorem isUnit_shift (P : HermitianMat I ℂ) (hP : P.mat.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    IsUnit (P.mat + u • (1 : Matrix I I ℂ)) :=
  (hP.add_posSemidef (Matrix.PosSemidef.one.smul hu)).isUnit

/-- The integrand linear in the ray parameter is the negative shift derivative
of the trace pairing with the original positive matrix times the resolvent. -/
theorem linear_coefficient_primitive (P W : Matrix I I ℂ) (u : ℝ)
    (hu : IsUnit (P + u • (1 : Matrix I I ℂ))) :
    let R := resolvent P u
    HasDerivAt (fun z : ℝ => -((W * P * resolvent P z).trace.re))
      ((W * R - u • ((R * W) * R)).trace.re) u := by
  let R := resolvent P u
  let : NormedSpace ℝ (Matrix I I ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix I I ℂ)
  let L : Matrix I I ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap I ℂ (α := ℝ)).toContinuousLinearMap
  have hh := (L.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_resolvent P u hu).const_mul
    (W * P))).neg
  change HasDerivAt (fun z : ℝ => -((W * P * resolvent P z).trace.re))
    (-((W * P * (-R^2)).trace.re)) u at hh
  have hprod : (P + u • (1 : Matrix I I ℂ)) * R = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)
  have hpr : P * R = 1 - u • R := by
    exact eq_sub_of_add_eq (by simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using hprod)
  have hc : (W * P * R^2).trace = (W * R - u • ((R * W) * R)).trace := by
    rw [pow_two, ← Matrix.mul_assoc, Matrix.mul_assoc W P R, hpr, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
    rw [Matrix.trace_mul_comm (W * R) R, ← Matrix.mul_assoc R W R]
  simpa only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg, hc] using hh

end OperatorNorm

end
end StrongEntropyStateBridge
