module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

/-! A scalar Pinsker bound on the closed Bernoulli simplex. -/

set_option autoImplicit false
set_option warningAsError true

open Set

namespace StrongEntropyStateBridge

/-- Binary relative entropy bounds twice the square of the difference in probabilities.
The first probability may lie at either boundary of the simplex. -/
theorem bernoulli_pinsker {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    2 * (p - q)^2 ≤
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  let f : ℝ → ℝ := fun x =>
    x * Real.log x + (1 - x) * Real.log (1 - x) - 2 * x^2
  let f' : ℝ → ℝ := fun x => Real.log x - Real.log (1 - x) - 4 * x
  let f'' : ℝ → ℝ := fun x => x⁻¹ + (1 - x)⁻¹ - 4
  have hc : Continuous f := by
    apply (Real.continuous_mul_log.add (Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id))).sub
    fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f (f' x) x := by
    have hx₁ : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have h := ((Real.hasDerivAt_mul_log hx.1.ne').add
      ((Real.hasDerivAt_mul_log hx₁).comp x ((hasDerivAt_const x (c := (1 : ℝ))).sub
        (hasDerivAt_id x)))).sub (((hasDerivAt_id x).pow 2).const_mul 2)
    convert h using 1
    · ext y
      simp [f]
    · simp only [f', Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, id_eq]
      ring
  have hdd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f' (f'' x) x := by
    have hx₁ : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have h := (((hasDerivAt_id x).log hx.1.ne').sub
      ((((hasDerivAt_const x (c := (1 : ℝ))).sub (hasDerivAt_id x))).log hx₁)).sub
      ((hasDerivAt_id x).const_mul 4)
    convert h using 1
    · ext y
      simp [f']
    · simp only [f'', Pi.sub_apply, id_eq, zero_sub, div_eq_mul_inv]
      ring
  have hnonneg (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 ≤ f'' x := by
    dsimp only [f'']
    have h₀ := hx.1
    have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
    field_simp
    nlinarith only [sq_nonneg (2 * x - 1)]
  have hconv : ConvexOn ℝ (Icc 0 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hc.continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hdd x hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact hnonneg
  have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hs : f q + f' q * (p - q) ≤ f p := by
    rcases lt_trichotomy q p with h | rfl | h
    · have hsec := hconv.le_slope_of_hasDerivAt hq' hp h (hd q hq)
      rw [slope_def_field] at hsec
      exact (by linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hsec])
    · simp
    · have hsec := hconv.slope_le_of_hasDerivAt hp hq' h (hd q hq)
      rw [slope_def_field] at hsec
      have hmul := (div_le_iff₀ (sub_pos.mpr h)).mp hsec
      nlinarith only [hmul]
  dsimp only [f, f'] at hs
  nlinarith only [hs]

end StrongEntropyStateBridge
