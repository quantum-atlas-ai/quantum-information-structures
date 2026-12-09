module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The endpoint interpolation argument for the fourth-order remainder. -/

set_option autoImplicit false
set_option warningAsError true

namespace StrongEntropyStateBridge

/-- A quadratic-plus-cubic expansion with bounded fourth-order error propagates
a lower bound from two symmetric endpoints to any positive interior point. -/
theorem symmetric_secant_bound (r : ℝ → ℝ) {h K a b s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s) (hK : 0 ≤ K)
    (hlo : -h ≤ r (-s)) (hhi : -h ≤ r s)
    (elo : |r (-s) - (a * (-s)^2 + b * (-s)^3)| ≤ K * (-s)^4)
    (ehi : |r s - (a * s^2 + b * s^3)| ≤ K * s^4)
    (et : |r t - (a * t^2 + b * t^3)| ≤ K * t^4) :
    -(h / s^2 + 2 * K * s^2) * t^2 ≤ r t := by
  have hsq : 0 < s^2 := sq_pos_of_pos hs
  have hleft : -(h / s^2) - K * s^2 ≤ a - s * b := by
    refine le_of_mul_le_mul_right ?_ hsq
    have he := (abs_le.mp elo).2
    have hd : h / s^2 * s^2 = h := div_mul_cancel₀ h hsq.ne'
    calc
      (-(h / s^2) - K * s^2) * s^2 = -h - K * s^4 := by
        rw [sub_mul, neg_mul, hd]
        ring
      _ ≤ (a - s * b) * s^2 := by nlinarith only [hlo, he]
  have hright : -(h / s^2) - K * s^2 ≤ a + s * b := by
    refine le_of_mul_le_mul_right ?_ hsq
    have he := (abs_le.mp ehi).2
    have hd : h / s^2 * s^2 = h := div_mul_cancel₀ h hsq.ne'
    calc
      (-(h / s^2) - K * s^2) * s^2 = -h - K * s^4 := by
        rw [sub_mul, neg_mul, hd]
        ring
      _ ≤ (a + s * b) * s^2 := by nlinarith only [hhi, he]
  have hinterior : -(h / s^2) - K * s^2 ≤ a + t * b := by
    by_cases hb : 0 ≤ b
    · have hh := mul_le_mul_of_nonneg_right (show -s ≤ t by linarith) hb
      linarith only [hh, hleft]
    · have hh := mul_le_mul_of_nonpos_right hts (le_of_not_ge hb)
      linarith only [hh, hright]
  have hz : K * t^2 ≤ K * s^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hK
  have hcoeff : -(h / s^2 + 2 * K * s^2) ≤ a + t * b - K * t^2 := by
    linarith only [hinterior, hz]
  calc
    _ ≤ (a + t * b - K * t^2) * t^2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)
    _ = a * t^2 + b * t^3 - K * t^4 := by ring
    _ ≤ r t := by nlinarith only [(abs_le.mp et).1]

/-- The symmetric endpoint radius gives the square-root modulus once the
fourth-order expansion is available on the short ray. -/
theorem signed_ray_bound (r : ℝ → ℝ) {m h t : ℝ}
    (hm : 0 < m) (hh : 0 < h) (ht : 0 < t)
    (hr : -h ≤ r t)
    (hexpand :
      let s := m / 2 * Real.sqrt (Real.sqrt h)
      ∃ a b : ℝ, -h ≤ r (-s) ∧ -h ≤ r s ∧
        ∀ v : ℝ, |v| ≤ s →
          |r v - (a * v^2 + b * v^3)| ≤ (8 / (3 * m^3)) * v^4) :
    -((4 / m^2 + 4 / (3 * m)) * Real.sqrt h) * t^2 ≤ r t := by
  let s := m / 2 * Real.sqrt (Real.sqrt h)
  let K := 8 / (3 * m^3)
  have hs : 0 < s := mul_pos (half_pos hm) (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hh))
  have hs2 : s^2 = m^2 / 4 * Real.sqrt h := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg h)]
    ring
  have hquot : h / s^2 = (4 / m^2) * Real.sqrt h := by
    rw [hs2]
    have hp := Real.sqrt_pos_of_pos hh
    have hroot := Real.sq_sqrt hh.le
    field_simp
    nlinarith only [hroot]
  have herr : 2 * K * s^2 = (4 / (3 * m)) * Real.sqrt h := by
    rw [hs2]
    dsimp only [K]
    field_simp
    ring
  by_cases hts : t ≤ s
  · obtain ⟨a, b, hlo, hhi, hpoly⟩ := hexpand
    have hh' := symmetric_secant_bound r hs ht hts (by positivity : 0 ≤ K) hlo hhi
      (hpoly (-s) (by rw [abs_neg, abs_of_pos hs]))
      (hpoly s (by rw [abs_of_pos hs]))
      (hpoly t ((abs_of_pos ht).trans_le hts))
    rw [hquot, herr] at hh'
    convert hh' using 2
    ring
  · have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (le_of_not_ge hts) 2)
        (div_nonneg hh.le (sq_nonneg s))
    have hcancel : h / s^2 * s^2 = h := div_mul_cancel₀ h (sq_pos_of_pos hs).ne'
    rw [hcancel, hquot] at hmul
    have hrem : 0 ≤ (4 / (3 * m) * Real.sqrt h) * t^2 := by positivity
    nlinarith only [hmul, hrem, hr]

end StrongEntropyStateBridge
