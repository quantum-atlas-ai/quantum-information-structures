module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

/-! Exact integration of the scalar kernel for the fourth-order trace remainder. -/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory

namespace StrongEntropyStateBridge

/-- The fourth-order resolvent remainder admits the constant (1/(12 b^3))
uniformly over every finite cutoff. -/
theorem fourth_kernel_integral_le {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    (∫ u in (0 : ℝ)..T, u / (b + u)^5) ≤ 1 / (12 * b^3) := by
  let F : ℝ → ℝ := fun u => -(1 / (3 * (b + u)^3)) + b / (4 * (b + u)^4)
  have hD (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) T) :
      HasDerivAt F (u / (b + u)^5) u := by
    have hu0 : 0 ≤ u := by
      rw [uIcc_of_le hT] at hu
      exact hu.1
    have hx : b + u ≠ 0 := (add_pos_of_pos_of_nonneg hb hu0).ne'
    have hg := (hasDerivAt_id u).const_add b
    have h₃ := ((hasDerivAt_const u (c := (-1 : ℝ))).div
      ((hg.pow 3).const_mul 3) (by positivity : 3 * (b + u)^3 ≠ 0))
    have h₄ := ((hasDerivAt_const u (c := b)).div
      ((hg.pow 4).const_mul 4) (by positivity : 4 * (b + u)^4 ≠ 0))
    convert h₃.add h₄ using 1
    · ext v
      simp [F, neg_div]
    · simp only [Pi.pow_apply, id_eq]
      field_simp [hx]
      ring
  have hi : IntervalIntegrable (fun u : ℝ => u / (b + u)^5) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    apply continuous_id.continuousOn.div
    · fun_prop
    · intro x hx
      have hx0 : 0 ≤ x := by
        rw [uIcc_of_le hT] at hx
        exact hx.1
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi]
  have hF₀ : F 0 = -(1 / (12 * b^3)) := by
    dsimp only [F]
    rw [add_zero]
    field_simp
    ring
  have hFb : 0 < b + T := add_pos_of_pos_of_nonneg hb hT
  have hFT : F T ≤ 0 := by
    dsimp only [F]
    field_simp
    nlinarith only [hb, hT]
  linarith only [hF₀, hFT]

/-- The shifted resolvent kernels of degree at least three are integrable on the positive axis. -/
theorem integrable_kernel {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun u : ℝ => u / (b + u)^n) (Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ => u / (b + u)^n) (Ici 0) := by
    refine continuous_id.continuousOn.div (by fun_prop) ?_
    intro u hu
    exact pow_ne_zero _ (add_pos_of_pos_of_nonneg hb hu).ne'
  have hfinite := (hcont.mono (show Icc (0 : ℝ) 1 ⊆ Ici 0 from
    fun _ hx => hx.1)).integrableOn_Icc (μ := volume)
  have hlarge : IntegrableOn (fun u : ℝ => u / (b + u)^n) (Ioi 1) := by
    have hinv : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) := by
      convert (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num)
        (by norm_num)).congr_fun ?_ measurableSet_Ioi using 1
      intro u _
      change u ^ (-(2 : ℕ) : ℝ) = (u^2)⁻¹
      rw [Real.rpow_neg_natCast]
      rfl
    refine hinv.mono' ((hcont.mono (show Ioi (1 : ℝ) ⊆ Ici 0 from fun _ hx =>
      mem_Ici.mpr (zero_le_one.trans (mem_Ioi.mp hx).le))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have h1 : 1 ≤ u := hu.le
    have h0 : 0 < u := zero_lt_one.trans hu
    have hbu : 0 < b + u := add_pos hb h0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : u^3 ≤ (b + u)^n :=
      (pow_le_pow_left₀ h0.le (by linarith) 3).trans
        (pow_le_pow_right₀ (by linarith) hn)
    calc
      u / (b + u)^n ≤ u / u^3 := div_le_div_of_nonneg_left h0.le (by positivity) hpow
      _ = (u^2)⁻¹ := by field_simp
  exact (hfinite.union hlarge).mono_set (by
    intro u hu
    by_cases hu' : u ≤ 1
    · exact Or.inl ⟨hu.le, hu'⟩
    · exact Or.inr (lt_of_not_ge hu'))

end StrongEntropyStateBridge
