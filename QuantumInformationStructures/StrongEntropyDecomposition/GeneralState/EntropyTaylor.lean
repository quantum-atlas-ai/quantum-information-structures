module

public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.LogApproximation
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.ResolventIntegral
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.StateGeometry

@[expose] public section

/-! A uniform fourth-order trace-log remainder for affine Hermitian rays. -/

set_option autoImplicit false
set_option warningAsError true

open HermitianMat Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace StrongEntropyStateBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A nonnegative shift adds to the spectral floor of the resolvent denominator. -/
private theorem norm_resolvent_le (P : HermitianMat I ℂ) {b u : ℝ}
    (hb : 0 < b) (hP : b • (1 : HermitianMat I ℂ) ≤ P) (hu : 0 ≤ u) :
    ‖resolvent P.mat u‖ ≤ (b + u)⁻¹ := by
  have hmat : b • (1 : Matrix I I ℂ) ≤ P.mat := by
    rw [Matrix.le_iff]
    simpa only [mat_sub, mat_smul, mat_one] using (HermitianMat.le_iff.mp hP)
  have hshift : algebraMap ℝ (Matrix I I ℂ) (b+u) ≤ P.mat + u • (1 : Matrix I I ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, add_smul]
    exact add_le_add_left hmat _
  exact inverse_norm_le_inv_floor _ (add_pos_of_pos_of_nonneg hb hu) hshift

/-- The shifted inverse tends to zero on the positive ray. -/
private theorem tendsto_resolvent_zero (P : HermitianMat I ℂ) {b : ℝ}
    (hb : 0 < b) (hP : b • (1 : HermitianMat I ℂ) ≤ P) :
    Tendsto (resolvent P.mat) (atTop : Filter ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Tendsto (fun u : ℝ => b + u) atTop atTop :=
    tendsto_atTop_add_const_left _ b tendsto_id
  have hinv : Tendsto (fun u : ℝ => (b+u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hle : ∀ᶠ u : ℝ in atTop, ‖resolvent P.mat u‖ ≤ (b+u)⁻¹ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact norm_resolvent_le P hb hP hu
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hle hinv

/-- The resolvent is continuous on the nonnegative shift ray. -/
private theorem continuousOn_resolvent (P : HermitianMat I ℂ) (hP : P.mat.PosDef) :
    ContinuousOn (resolvent P.mat) (Ici 0) :=
  fun u hu => (hasDerivAt_resolvent P.mat u (isUnit_shift P hP hu)).continuousAt.continuousWithinAt

omit [DecidableEq I] in
/-- Move a real matrix coefficient through the trace. -/
private theorem re_trace_smul (z : ℝ) (X : Matrix I I ℂ) :
    ((z • X).trace).re = z * X.trace.re := by
  rw [Matrix.trace_smul]
  exact RCLike.smul_re z X.trace

omit [DecidableEq I] in
/-- Taking the real part of a matrix trace preserves continuity on a set. -/
private theorem continuousOn_reTrace {f : ℝ → Matrix I I ℂ} {U : Set ℝ}
    (hf : ContinuousOn f U) : ContinuousOn (fun u => (f u).trace.re) U :=
  (Complex.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn hf

/-- The real trace pairing with a shifted inverse tends to zero at infinity. -/
private theorem tendsto_linear_boundary_zero (P W : HermitianMat I ℂ) {b : ℝ}
    (hb : 0 < b) (hP : b • (1 : HermitianMat I ℂ) ≤ P) :
    Tendsto (fun T : ℝ => -((W.mat * P.mat * resolvent P.mat T).trace.re)) atTop (𝓝 0) := by
  have hc : Continuous (fun X : Matrix I I ℂ => -((W.mat * P.mat * X).trace.re)) := by
    fun_prop
  simpa only [Function.comp_def, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero] using
    hc.continuousAt.tendsto.comp (tendsto_resolvent_zero P hb hP)

/-- Taylor coefficients for the trace-log divergence, with one constant valid for
all affine points having the same floor. -/
theorem trace_log_cubic_remainder (P W : HermitianMat I ℂ) {b : ℝ}
    (hb : 0 < b) (hP : b • (1 : HermitianMat I ℂ) ≤ P)
    (hW : W.mat.traceNorm ≤ 1) (htrW : W.trace = 0) :
    ∃ a c : ℝ, ∀ v : ℝ, b • (1 : HermitianMat I ℂ) ≤ P + v • W →
      |⟪P + v • W, (P + v • W).log - P.log⟫_ℝ - (a*v^2 + c*v^3)| ≤ v^4 / (12*b^3) := by
  let R : ℝ → Matrix I I ℂ := resolvent P.mat
  let L : ℝ → ℝ := fun u => (W.mat * R u - u • ((R u * W.mat) * R u)).trace.re
  let A : ℝ → ℝ := fun u => u * (((R u * W.mat)^2 * R u).trace.re)
  let C : ℝ → ℝ := fun u => -u * (((R u * W.mat)^3 * R u).trace.re)
  have hPd := posDef_of_floor P hb hP
  have hw : ‖W.mat‖ ≤ 1 := (opNorm_le_traceNorm W).trans hW
  have hR : ContinuousOn R (Ici 0) := continuousOn_resolvent P hPd
  have hRW : ContinuousOn (fun u => R u * W.mat) (Ici 0) := hR.mul continuousOn_const
  have h_L_cont : ContinuousOn L (Ici 0) := by
    apply continuousOn_reTrace
    exact (continuousOn_const.mul hR).sub (continuous_id.continuousOn.smul (hRW.mul hR))
  have h_A_cont : ContinuousOn A (Ici 0) := by
    exact continuous_id.continuousOn.mul (continuousOn_reTrace ((hRW.pow 2).mul hR))
  have h_C_cont : ContinuousOn C (Ici 0) := by
    exact continuous_id.continuousOn.neg.mul (continuousOn_reTrace ((hRW.pow 3).mul hR))
  have h_A_int : IntegrableOn A (Ioi 0) := by
    refine (integrable_kernel hb (n := 3) (by decide)).mono'
      ((h_A_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hr : ‖R u‖ ≤ (b + u)⁻¹ := norm_resolvent_le P hb hP hu.le
    have he := resolvent_trace_power_le (R u) W.mat (R u) 1 (by decide) hr hr hw hW
    simpa [A, Real.norm_eq_abs, abs_mul, abs_of_pos (mem_Ioi.mp hu), inv_pow, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left he hu.le
  have h_C_int : IntegrableOn C (Ioi 0) := by
    refine (integrable_kernel hb (n := 4) (by decide)).mono'
      ((h_C_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hr : ‖R u‖ ≤ (b + u)⁻¹ := norm_resolvent_le P hb hP hu.le
    have he := resolvent_trace_power_le (R u) W.mat (R u) 2 (by decide) hr hr hw hW
    simpa [C, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (mem_Ioi.mp hu), inv_pow,
      div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left he hu.le
  refine ⟨∫ u in Ioi 0, A u, ∫ u in Ioi 0, C u, ?_⟩
  intro v hv
  let Q := P + v • W
  let T : ℝ → Matrix I I ℂ := resolvent Q.mat
  let E : ℝ → ℝ := fun u => v^4 * u * (((R u * W.mat)^4 * T u).trace.re)
  have hQd := posDef_of_floor Q hb hv
  have hT : ContinuousOn T (Ici 0) := continuousOn_resolvent Q hQd
  have h_E_cont : ContinuousOn E (Ici 0) := by
    exact (continuousOn_const.mul continuous_id.continuousOn).mul
      (continuousOn_reTrace ((hRW.pow 4).mul hT))
  have hL₀ : -((W.mat * P.mat * R 0).trace.re) = 0 := by
    have hpR : P.mat * R 0 = 1 := by
      unfold R resolvent
      rw [zero_smul, add_zero]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPd.isUnit)
    rw [Matrix.mul_assoc, hpR, Matrix.mul_one]
    change -W.trace = 0
    rw [htrW, neg_zero]
  have hcut (l : ℝ) (hl : 0 ≤ l) :
      ⟪Q, Q.logApprox l - P.logApprox l⟫_ℝ =
        v * (-((W.mat * P.mat * R l).trace.re)) +
        v^2 * (∫ u in 0..l, A u) + v^3 * (∫ u in 0..l, C u) +
        ∫ u in 0..l, E u := by
    have hsub : uIcc (0 : ℝ) l ⊆ Ici 0 := by
      rw [uIcc_of_le hl]
      exact fun _ hx => hx.1
    have il := (h_L_cont.mono hsub).intervalIntegrable (μ := volume)
    have ia := ((h_A_cont.mono hsub).const_mul (v^2)).intervalIntegrable (μ := volume)
    have ic := ((h_C_cont.mono hsub).const_mul (v^3)).intervalIntegrable (μ := volume)
    have ie := (h_E_cont.mono hsub).intervalIntegrable (μ := volume)
    rw [logApprox_divergence_eq Q P hQd hPd hl]
    have hinter : ∫ u in (0 : ℝ)..l, L u = -((W.mat * P.mat * R l).trace.re) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => linear_coefficient_primitive P.mat W.mat u (isUnit_shift P hPd (hsub hu)))
        il, hL₀, sub_zero]
    have hcongr :
        (∫ u in (0 : ℝ)..l, ⟪Q, (P + u • 1)⁻¹ - (Q + u • 1)⁻¹⟫_ℝ) =
        ∫ u in (0 : ℝ)..l, v * L u + v^2 * A u + v^3 * C u + E u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hp := isUnit_shift P hPd (hsub hu)
      have hq := isUnit_shift Q hQd (hsub hu)
      have hh := relative_resolvent_cubic P.mat W.mat (u : ℂ) (v : ℂ) hp hq
      have hM : Q.mat * (R u - T u) =
        v • (W.mat * R u - u • ((R u * W.mat) * R u)) +
        (u*v^2 : ℝ) • ((R u*W.mat)^2 * R u) -
        (u*v^3 : ℝ) • ((R u*W.mat)^3 * R u) +
        (u*v^4 : ℝ) • ((R u*W.mat)^4 * T u) := by
        change Q.mat * (R u - T u) =
          (v : ℂ) • (W.mat * R u - (u : ℂ) • ((R u * W.mat) * R u)) +
          ((u*v^2 : ℝ) : ℂ) • ((R u*W.mat)^2 * R u) -
          ((u*v^3 : ℝ) : ℂ) • ((R u*W.mat)^3 * R u) +
          ((u*v^4 : ℝ) : ℂ) • ((R u*W.mat)^4 * T u)
        push_cast
        exact hh
      change (Q.mat * (R u - T u)).trace.re =
        v * L u + v^2 * A u + v^3 * C u + E u
      rw [hM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
        Complex.add_re, Complex.sub_re, Complex.add_re,
        re_trace_smul, re_trace_smul, re_trace_smul, re_trace_smul]
      dsimp only [L, A, C, E]
      ring
    have il' := ((h_L_cont.mono hsub).const_mul v).intervalIntegrable (μ := volume)
    rw [hcongr, intervalIntegral.integral_add ((il'.add ia).add ic) ie,
      intervalIntegral.integral_add (il'.add ia) ic, intervalIntegral.integral_add il' ia,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hinter]
  have htail (l : ℝ) (hl : 0 ≤ l) :
      |∫ u in (0 : ℝ)..l, E u| ≤ v^4 / (12*b^3) := by
    have hsub : uIcc (0 : ℝ) l ⊆ Ici 0 := by
      rw [uIcc_of_le hl]
      exact fun _ hx => hx.1
    have heI := (h_E_cont.mono hsub).intervalIntegrable (μ := volume)
    have hkI : IntervalIntegrable (fun u : ℝ => v^4 * (u / (b + u)^5)) volume 0 l := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (continuous_id.continuousOn.div (by fun_prop) ?_)
      exact fun u hu => pow_ne_zero _ (add_pos_of_pos_of_nonneg hb (hsub hu)).ne'
    calc
      _ ≤ ∫ u in (0 : ℝ)..l, |E u| := intervalIntegral.abs_integral_le_integral_abs hl
      _ ≤ ∫ u in (0 : ℝ)..l, v^4 * (u / (b + u)^5) := by
        apply intervalIntegral.integral_mono_on hl heI.abs hkI
        intro u hu
        have h0 : 0 ≤ u := hu.1
        have hr := norm_resolvent_le P hb hP h0
        have ht := norm_resolvent_le Q hb hv h0
        have hh := resolvent_trace_factor_le (R u) W.mat (T u) hr ht hw hW
        simpa [E, abs_mul, abs_of_nonneg h0, abs_of_nonneg (show 0 ≤ v^4 by positivity),
          inv_pow, div_eq_mul_inv, mul_assoc] using
          mul_le_mul_of_nonneg_left hh (show 0 ≤ v^4 * u by positivity)
      _ ≤ v^4 / (12*b^3) := by
        rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (fourth_kernel_integral_le hb hl) (by positivity)
  let rest : ℝ → ℝ := fun l => v * (-((W.mat * P.mat * R l).trace.re)) +
    v^2 * (∫ u in 0..l, A u) + v^3 * (∫ u in 0..l, C u)
  have hrest : Tendsto rest atTop
      (𝓝 (v^2 * (∫ u in Ioi 0, A u) + v^3 * (∫ u in Ioi 0, C u))) := by
    simpa [rest] using (((tendsto_linear_boundary_zero P W hb hP).const_mul v).add
      ((intervalIntegral_tendsto_integral_Ioi 0 h_A_int tendsto_id).const_mul (v^2))).add
      ((intervalIntegral_tendsto_integral_Ioi 0 h_C_int tendsto_id).const_mul (v^3))
  have hlim := ((tendsto_logApprox_divergence Q P hQd hPd).sub hrest).abs
  rw [mul_comm (∫ u in Ioi 0, A u), mul_comm (∫ u in Ioi 0, C u)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
  rw [hcut l hl]
  change |rest l + (∫ u in (0 : ℝ)..l, E u) - rest l| ≤ _
  rw [add_sub_cancel_left]
  exact htail l hl

end
end StrongEntropyStateBridge
