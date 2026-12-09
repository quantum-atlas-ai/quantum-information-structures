module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Scalar steps in the tensor-power Bell-fidelity argument.

-/

set_option autoImplicit false

namespace NptWerner8

/-- The overlap with (|00⟩ + |11⟩)/√2 from diagonal sum and real coherence. -/
noncomputable def overlap (s c : ℝ) : ℝ := (s + 2 * c) / 2

/-- The universal scalar optimization in the Bell-fidelity argument. -/
theorem bell_bound (s c : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hc : 2 * c ≤ Real.sqrt (s * (1 - s))) :
    overlap s c ≤ (1 + Real.sqrt 2) / 4 := by
  have hy := Real.sq_sqrt (mul_nonneg hs (sub_nonneg.mpr hs₁))
  have hz := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hy₀ := Real.sqrt_nonneg (s * (1 - s))
  have hz₀ := Real.sqrt_nonneg (2 : ℝ)
  have hsq : (2 * s + 2 * Real.sqrt (s * (1 - s)) - 1) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (2 * s - 1 - 2 * Real.sqrt (s * (1 - s)))]
  have hlin : 2 * s + 2 * Real.sqrt (s * (1 - s)) - 1 ≤ Real.sqrt 2 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < 2 * s + 2 * Real.sqrt (s * (1 - s)) - 1 + Real.sqrt 2 by linarith)
    nlinarith
  unfold overlap
  linarith

/-- The universal bound is strictly below unit Bell fidelity. -/
theorem bell_bound_lt_one : (1 + Real.sqrt 2) / 4 < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h₀ := Real.sqrt_nonneg (2 : ℝ)
  by_contra! h'
  nlinarith

/-- A uniform constant in front of all tensor powers disappears by Archimedeanness. -/
theorem tensor_power_bound (c g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) (hhg : h ≤ g)
    (hp : ∀ t : ℕ, c ^ (t + 1) ≤ 2 * g ^ (t + 1) + 2 * h ^ (t + 1)) : c ≤ g := by
  by_cases hg₀ : g = 0
  · have hh₀ : h = 0 := le_antisymm (by simpa [hg₀] using hhg) hh
    simpa [hg₀, hh₀] using hp 0
  · have hgp : 0 < g := lt_of_le_of_ne hg (Ne.symm hg₀)
    by_contra! hgc
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (4 : ℝ) ((one_lt_div hgp).2 hgc)
    have ht' : (4 : ℝ) < (c / g) ^ (t + 1) :=
      ht.trans_le (pow_le_pow_right₀ ((one_lt_div hgp).2 hgc).le (Nat.le_succ t))
    rw [div_pow, lt_div_iff₀ (pow_pos hgp _)] at ht'
    have hm := pow_le_pow_left₀ hh hhg (t + 1)
    linarith [hp t]

/-- The two diagonal-product geometric means give the final coherence estimate. -/
theorem coherence_bound (c a b : ℝ) (hc : c ≤ Real.sqrt a)
    (hp : ∀ t : ℕ, c ^ (t + 1) ≤
      2 * Real.sqrt (Real.sqrt a * Real.sqrt b) ^ (t + 1) +
        2 * Real.sqrt b ^ (t + 1)) :
    c ≤ Real.sqrt (Real.sqrt a * Real.sqrt b) := by
  have ha' := Real.sqrt_nonneg a
  have hb' := Real.sqrt_nonneg b
  have hsq := Real.sq_sqrt (mul_nonneg ha' hb')
  have hg := Real.sqrt_nonneg (Real.sqrt a * Real.sqrt b)
  by_cases h : Real.sqrt b ≤ Real.sqrt (Real.sqrt a * Real.sqrt b)
  · exact tensor_power_bound _ _ _ hg hb' h hp
  · have h := lt_of_not_ge h
    apply hc.trans
    by_contra! h'
    have hapos : 0 < Real.sqrt a := hg.trans_lt h'
    have hs : Real.sqrt (Real.sqrt a * Real.sqrt b) ^ 2 < Real.sqrt a * Real.sqrt b := by
      calc
        _ ≤ Real.sqrt a ^ 2 := by gcongr
        _ < _ := by
          by_cases hab : Real.sqrt a < Real.sqrt b
          · simpa [pow_two] using mul_lt_mul_of_pos_left hab hapos
          · have hle : Real.sqrt b ≤ Real.sqrt a := le_of_not_gt hab
            have : Real.sqrt b ^ 2 ≤ Real.sqrt a * Real.sqrt b := by
              simpa [pow_two] using mul_le_mul_of_nonneg_right hle hb'
            nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt b +
              Real.sqrt (Real.sqrt a * Real.sqrt b) by linarith)]
    exact (lt_irrefl _ (hsq ▸ hs))

/-- The normalized recurrence round preserves fidelity above one half and improves it. -/
theorem recurrence_improves (f : ℝ) (hf : 1 / 2 < f) (h₁ : f < 1) :
    let q := (1 - f) / 3
    f < (f ^ 2 + q ^ 2) / (f ^ 2 + 2*f*q + 5*q^2) := by
  dsimp
  let q : ℝ := (1 - f) / 3
  change f < (f ^ 2 + q ^ 2) / (f ^ 2 + 2*f*q + 5*q^2)
  have hq : 0 < q := by dsimp [q]; linarith
  have hf₀ : 0 < f := by linarith
  have hd : 0 < f ^ 2 + 2*f*q + 5*q^2 := by
    nlinarith [mul_pos hf₀ hq, sq_pos_of_pos hf₀, sq_nonneg q]
  apply (lt_div_iff₀ hd).2
  have hn : (1 - f) * (4*f - 1) * (2*f - 1) / 9 > 0 :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
  have hid : f ^ 2 + q ^ 2 - f * (f ^ 2 + 2*f*q + 5*q^2) =
      (1 - f) * (4*f - 1) * (2*f - 1) / 9 := by dsimp [q]; ring
  linarith

/-- Positivity and the balanced estimate on every power imply the normalized Bell bound. -/
theorem fidelity_of_power_estimates
    (p00 p01 p10 p11 c : ℝ) (h00 : 0 ≤ p00) (h01 : 0 ≤ p01)
    (h10 : 0 ≤ p10) (h11 : 0 ≤ p11) (ht : p00 + p01 + p10 + p11 = 1)
    (hpos : c ≤ Real.sqrt (p00 * p11))
    (htensor : ∀ t : ℕ, c ^ (t + 1) ≤
      2 * Real.sqrt (Real.sqrt (p00 * p11) * Real.sqrt (p01 * p10)) ^ (t + 1) +
        2 * Real.sqrt (p01 * p10) ^ (t + 1)) :
    overlap (p00 + p11) c ≤ (1 + Real.sqrt 2) / 4 := by
  have hc := coherence_bound c (p00 * p11) (p01 * p10) hpos htensor
  have h₀ : Real.sqrt (p00 * p11) ≤ (p00 + p11) / 2 := by
    rw [Real.sqrt_le_left (by linarith : 0 ≤ (p00 + p11) / 2)]
    nlinarith [sq_nonneg (p00 - p11)]
  have h₁ : Real.sqrt (p01 * p10) ≤ (1 - (p00 + p11)) / 2 := by
    rw [Real.sqrt_le_left (by linarith : 0 ≤ (1 - (p00 + p11)) / 2)]
    have hs : 1 - (p00 + p11) = p01 + p10 := by linarith
    rw [hs]
    nlinarith [sq_nonneg (p01 - p10)]
  have h₂ : Real.sqrt (Real.sqrt (p00 * p11) * Real.sqrt (p01 * p10)) ≤
      Real.sqrt ((p00 + p11) * (1 - (p00 + p11)) / 4) := by
    apply Real.sqrt_le_sqrt
    rw [show (p00 + p11) * (1 - (p00 + p11)) / 4 =
        ((p00 + p11) / 2) * ((1 - (p00 + p11)) / 2) by ring]
    gcongr
  have h₃ : Real.sqrt ((p00 + p11) * (1 - (p00 + p11)) / 4) =
      Real.sqrt ((p00 + p11) * (1 - (p00 + p11))) / 2 := by
    rw [Real.sqrt_div (mul_nonneg (by linarith) (by linarith)), show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  apply bell_bound _ _ (by linarith) (by linarith)
  linarith

/-- Finite positive trace sums preserve a common fidelity bound. -/
theorem fidelity_sum_bound {ι : Type*} [Fintype ι] (f trace : ι → ℝ) (C : ℝ)
    (h : ∀ i, f i ≤ C * trace i) (ht : 0 < ∑ i, trace i) :
    (∑ i, f i) / (∑ i, trace i) ≤ C := by
  apply (div_le_iff₀ ht).2
  simpa only [Finset.mul_sum] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i)

end NptWerner8
