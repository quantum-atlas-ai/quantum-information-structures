module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Copy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert

noncomputable section

open Real Set

/-- Scalar relative entropy of unnormalized masses, used on common support. -/
def divTerm (p q : ℝ) : ℝ := p * Real.log (p / q) - p + q

/-- The relative entropy contribution vanishes at a jointly null event. -/
@[simp] theorem divTerm_zero : divTerm 0 0 = 0 := by simp [divTerm]

/-- The relative entropy contribution of a product splits into the two log ratios and the mass correction. -/
theorem divTerm_mul (p q a b : ℝ) (hp : p = 0 ↔ q = 0) (ha : a = 0 ↔ b = 0) :
    divTerm (p * a) (q * b) = a * (divTerm p q + p - q) +
      p * (divTerm a b + a - b) - p * a + q * b := by
  by_cases h : p = 0
  · simp [h, hp.mp h]
  by_cases hh : a = 0
  · simp [hh, ha.mp hh]
  rw [divTerm, mul_div_mul_comm, Real.log_mul (div_ne_zero h (mt hp.mpr h))
    (div_ne_zero hh (mt ha.mpr hh))]
  unfold divTerm
  ring

/-- Scaling both masses by the same factor scales the contribution linearly. -/
theorem divTerm_scale (t p q : ℝ) :
    divTerm (t * p) (t * q) = t * divTerm p q := by
  by_cases h : t = 0
  · simp [h]
  rw [divTerm, mul_div_mul_left _ _ h]
  unfold divTerm
  ring

/-- Merging records of common support does not increase their total divergence. -/
theorem divTerm_add_le {p q a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (h₁ : q = 0 → p = 0) (h₂ : b = 0 → a = 0) :
    divTerm (p + a) (q + b) ≤ divTerm p q + divTerm a b := by
  rcases hq.eq_or_lt with hz | hq
  · simp [hz.symm, h₁ hz.symm]
  rcases hb.eq_or_lt with hz | hb
  · simp [hz.symm, h₂ hz.symm]
  have hs : 0 < q + b := add_pos hq hb
  have hsum : q / (q + b) + b / (q + b) = 1 := by
    rw [← add_div, div_self hs.ne']
  have hj := strictConvexOn_mul_log.convexOn.2
    (show p / q ∈ Ici (0 : ℝ) from div_nonneg hp hq.le)
    (show a / b ∈ Ici (0 : ℝ) from div_nonneg ha hb.le)
    (show 0 ≤ q / (q + b) from div_nonneg hq.le hs.le)
    (show 0 ≤ b / (q + b) from div_nonneg hb.le hs.le) hsum
  simp only [smul_eq_mul] at hj
  have hh : q / (q + b) * (p / q) + b / (q + b) * (a / b) = (p + a) / (q + b) := by
    field_simp
  rw [hh] at hj
  have hc := mul_le_mul_of_nonneg_left hj hs.le
  have mul_cancel (x y : ℝ) (hy : y ≠ 0) : y * (x / y) = x := by field_simp
  have lh : (q + b) * ((p + a) / (q + b) * log ((p + a) / (q + b))) =
      (p + a) * log ((p + a) / (q + b)) := by rw [← mul_assoc, mul_cancel _ _ hs.ne']
  have r₁ : (q + b) * (q / (q + b) * (p / q * log (p / q))) = p * log (p / q) := by
    rw [← mul_assoc, mul_cancel _ _ hs.ne', ← mul_assoc, mul_cancel _ _ hq.ne']
  have r₂ : (q + b) * (b / (q + b) * (a / b * log (a / b))) = a * log (a / b) := by
    rw [← mul_assoc, mul_cancel _ _ hs.ne', ← mul_assoc, mul_cancel _ _ hb.ne']
  rw [lh, mul_add, r₁, r₂] at hc
  unfold divTerm
  linarith

/-- The scalar divergence of a partial record is bounded by its copy charge. -/
theorem Copy.divTerm_le {m : ℕ} (hm : 0 < m) (s : Copy m) :
    divTerm s.yes s.no ≤ s.charge := by
  obtain ⟨hp, hq, hs⟩ := s.support hm
  rcases hq.eq_or_lt with hz | hq
  · rw [hz.symm, hs.mpr hz.symm, divTerm_zero]
    exact div_nonneg s.valid.v_nonneg (by positivity)
  have hp' : 0 < s.yes := lt_of_le_of_ne hp (Ne.symm (mt hs.mp hq.ne'))
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp' hq)) hp
  have he : s.yes * (s.yes / s.no - 1) - s.yes + s.no =
      (s.yes - s.no) ^ 2 / s.no := by field_simp; ring
  calc
    _ ≤ s.yes * (s.yes / s.no - 1) - s.yes + s.no :=
      add_le_add_left (sub_le_sub_right h s.yes) s.no
    _ = _ := he
    _ ≤ _ := (div_le_iff₀ hq).mpr (by simpa [mul_comm] using s.charge_bound hm)

private def slope (x : ℝ) : ℝ := log x - log (1 - x) - 4 * x

/-- The log-odds slope after subtracting the linear Pinsker correction is monotone. -/
private theorem slope_mono : MonotoneOn slope (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt slope (1 / x + 1 / (1 - x) - 4) x := by
    have h₁ := Real.hasDerivAt_log hx.1.ne'
    have h₂ := (Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    have h₃ := (hasDerivAt_id x).const_mul (4 : ℝ)
    convert (h₁.sub h₂).sub h₃ using 1
    · rfl
    · simp only [one_div]
      ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hm : x ∈ Ioo (0 : ℝ) 1 := interior_subset hx
    rw [(hd x hm).deriv]
    have h : 0 < x * (1 - x) := mul_pos hm.1 (sub_pos.mpr hm.2)
    apply nonneg_of_mul_nonneg_left _ h
    have he : (1 / x + 1 / (1 - x) - 4) * (x * (1 - x)) = (2 * x - 1) ^ 2 := by
      field_simp [hm.1.ne', (sub_pos.mpr hm.2).ne']
      ring
    rw [he]
    positivity

/-- Binary Pinsker holds for ordered acceptance probabilities in the interior case. -/
private theorem divTerm_binary_interior {p q : ℝ} (hq : 0 < q) (hp : p < 1) (hle : q ≤ p) :
    2 * (p - q) ^ 2 ≤ divTerm p q + divTerm (1 - p) (1 - q) := by
  have hq₁ : q < 1 := hle.trans_lt hp
  let f : ℝ → ℝ := fun x => divTerm x q + divTerm (1 - x) (1 - q) - 2 * (x - q) ^ 2
  have hd (x : ℝ) (hx : x ∈ Icc q p) : HasDerivAt f (slope x - slope q) x := by
    have hxp : 0 < x := hq.trans_le hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hp)
    have hl₁ := (Real.hasDerivAt_log hxp.ne').sub (hasDerivAt_const x (log q))
    have hl₂ := ((Real.hasDerivAt_log hx₁.ne').comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).sub (hasDerivAt_const x (log (1 - q)))
    have hh₁ := (((hasDerivAt_id x).mul hl₁).sub (hasDerivAt_id x)).add (hasDerivAt_const x q)
    have hh₂ := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul hl₂).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).add (hasDerivAt_const x (1 - q))
    have hh₃ := (((hasDerivAt_id x).sub (hasDerivAt_const x q)).pow 2).const_mul 2
    have raw := (hh₁.add hh₂).sub hh₃
    have adjusted := raw.congr_of_eventuallyEq (f₁ := f) (by
      filter_upwards [eventually_ne_nhds hxp.ne',
        (continuousAt_const.sub continuousAt_id).eventually_ne hx₁.ne'] with y hy hy₁
      change 1 - y ≠ 0 at hy₁
      simp [f, divTerm, Real.log_div hy hq.ne', Real.log_div hy₁ (sub_pos.mpr hq₁).ne'])
    convert adjusted using 1
    dsimp [slope]
    field_simp [hxp.ne', hx₁.ne']
    ring
  have hmono : MonotoneOn f (Icc q p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc q p)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : x ∈ Icc q p := interior_subset hx
      rw [(hd x hh).deriv, sub_nonneg]
      exact slope_mono ⟨hq, hq₁⟩ ⟨hq.trans_le hh.1, hh.2.trans_lt hp⟩ hh.1
  have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hf : f q = 0 := by simp [f, divTerm, hq.ne', (sub_pos.mpr hq₁).ne']
  rw [hf] at h
  exact sub_nonneg.mp h

/-- Binary Pinsker also applies at support-compatible endpoints. -/
theorem divTerm_binary {p q : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1) (hle : q ≤ p)
    (hz : q = 0 → p = 0) (ho : p = 1 → q = 1) :
    2 * (p - q) ^ 2 ≤ divTerm p q + divTerm (1 - p) (1 - q) := by
  rcases hq.eq_or_lt with hq | hq
  · rw [hq.symm, hz hq.symm]
    norm_num [divTerm]
  rcases hp.eq_or_lt with he | hp
  · rw [he, ho he]
    norm_num [divTerm]
  exact divTerm_binary_interior hq hp hle

end
end HypergraphCert
