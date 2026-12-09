module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# The H₁-kernel segment outside the Gurvits–Barnum ball

For a nonincreasing spectrum, `hildebrandFirst lam *ᵥ ![1, 1, 0] = 0` forces
`λ₁ = 3t`, `λ₂ = ⋯ = λ₆ = u` and `λ₇ = λ₈ = λ₉ = t`. Normalization `∑ λᵢ = 1`
cuts this down to `t ∈ [1/21, 1/11]` with `u = (1 - 6t)/5`. On that segment
`H₁` stays singular with kernel `(1,1,0)`, while `H₂` stays positive
semidefinite. The squared norm is `(96/5)(t - 1/16)² + 1/8`, so the segment
meets the Gurvits–Barnum sphere `∑ λᵢ² = 1/8` only at `t = 1/16` and lies
strictly outside it at every other parameter, including both endpoints.

`λ₅ = λ₆` throughout, so the question card's second block agrees with `H₂`
here. The segment does not separate the two conjunctions. It also does not
formalize partial transposition or absolute separability.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Middle eigenvalue on the normalized kernel segment. -/
def segmentTail (t : ℚ) : ℚ := (1 - 6 * t) / 5

/-- Spectrum `(3t, u, u, u, u, u, t, t, t)` with `u = segmentTail t`. -/
def segmentSpectrum (t : ℚ) : Fin 9 → ℚ
  | 0 => 3 * t
  | 1 | 2 | 3 | 4 | 5 => segmentTail t
  | 6 | 7 | 8 => t

theorem segmentTail_sub_self (t : ℚ) : segmentTail t - t = (1 - 11 * t) / 5 := by
  unfold segmentTail
  field_simp
  ring

theorem three_mul_sub_segmentTail (t : ℚ) :
    3 * t - segmentTail t = (21 * t - 1) / 5 := by
  unfold segmentTail
  field_simp
  ring

theorem segmentSpectrum_sum (t : ℚ) : ∑ i : Fin 9, segmentSpectrum t i = 1 := by
  rw [sum_fin9]
  simp only [segmentSpectrum, segmentTail]
  field_simp
  ring

theorem segmentSpectrum_sum_sq (t : ℚ) :
    ∑ i : Fin 9, segmentSpectrum t i ^ 2 = (96 * t ^ 2 - 12 * t + 1) / 5 := by
  rw [sum_fin9]
  simp only [segmentSpectrum, segmentTail]
  field_simp
  ring

/-- Gap from the Gurvits–Barnum threshold `1/8`, as a square. -/
theorem segment_ball_gap (t : ℚ) :
    (∑ i : Fin 9, segmentSpectrum t i ^ 2) - 1 / 8 = (96 / 5) * (t - 1 / 16) ^ 2 := by
  rw [segmentSpectrum_sum_sq]
  field_simp
  ring

theorem segment_ball_eq_iff (t : ℚ) :
    (∑ i : Fin 9, segmentSpectrum t i ^ 2) = 1 / 8 ↔ t = 1 / 16 := by
  rw [← sub_eq_zero, segment_ball_gap]
  constructor
  · intro h
    have h96 : (96 / 5 : ℚ) ≠ 0 := by norm_num
    have hsq : (t - 1 / 16) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left h96
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    norm_num

theorem segment_not_inside_ball (t : ℚ) : 1 / 8 ≤ ∑ i : Fin 9, segmentSpectrum t i ^ 2 := by
  have hnn : 0 ≤ (96 / 5) * (t - 1 / 16) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith [segment_ball_gap t]

theorem segment_bounds {t : ℚ} (hlo : 1 / 21 ≤ t) (hhi : t ≤ 1 / 11) :
    0 ≤ t ∧ t ≤ segmentTail t ∧ segmentTail t ≤ 3 * t ∧ 0 ≤ segmentTail t ∧
      segmentTail t ≤ 5 * t := by
  have h11 : 0 ≤ 1 - 11 * t := by linarith
  have h21 : 0 ≤ 21 * t - 1 := by linarith
  have hden : (0 : ℚ) ≤ 5 := by norm_num
  have htail : 0 ≤ segmentTail t - t := by
    rw [segmentTail_sub_self]
    exact div_nonneg h11 hden
  have hhead : 0 ≤ 3 * t - segmentTail t := by
    rw [three_mul_sub_segmentTail]
    exact div_nonneg h21 hden
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem segmentSpectrum_of_val (t : ℚ) (i : Fin 9) :
    segmentSpectrum t i =
      if i.1 = 0 then 3 * t else if i.1 ≤ 5 then segmentTail t else t := by
  fin_cases i <;> simp [segmentSpectrum]

theorem segmentSpectrum_antitone {t : ℚ} (hlo : 1 / 21 ≤ t) (hhi : t ≤ 1 / 11)
    (i j : Fin 9) (hij : i ≤ j) : segmentSpectrum t j ≤ segmentSpectrum t i := by
  obtain ⟨ht, htu, hut, _, _⟩ := segment_bounds hlo hhi
  simp only [Fin.le_iff_val_le_val] at hij
  rw [segmentSpectrum_of_val t i, segmentSpectrum_of_val t j]
  split_ifs <;> first | omega | linarith

theorem segment_sorted_normalized {t : ℚ} (hlo : 1 / 21 ≤ t) (hhi : t ≤ 1 / 11) :
    (∑ i : Fin 9, segmentSpectrum t i = 1) ∧
      (∀ i j : Fin 9, i ≤ j → segmentSpectrum t j ≤ segmentSpectrum t i) ∧
      1 / 8 ≤ ∑ i : Fin 9, segmentSpectrum t i ^ 2 ∧
      ((∑ i : Fin 9, segmentSpectrum t i ^ 2) = 1 / 8 ↔ t = 1 / 16) :=
  ⟨segmentSpectrum_sum t, segmentSpectrum_antitone hlo hhi, segment_not_inside_ball t,
    segment_ball_eq_iff t⟩

theorem segment_endpoint_flat : segmentSpectrum (1 / 11) = boundarySpectrum := by
  ext i
  fin_cases i <;> simp [segmentSpectrum, segmentTail, boundarySpectrum] <;> norm_num

theorem segment_outer_sum_sq :
    ∑ i : Fin 9, segmentSpectrum (1 / 21) i ^ 2 = 19 / 147 := by
  rw [segmentSpectrum_sum_sq]
  norm_num

theorem segment_outer_outside : 1 / 8 < ∑ i : Fin 9, segmentSpectrum (1 / 21) i ^ 2 := by
  rw [segment_outer_sum_sq]
  norm_num

theorem segment_sphere_sum_sq : ∑ i : Fin 9, segmentSpectrum (1 / 16) i ^ 2 = 1 / 8 :=
  (segment_ball_eq_iff (1 / 16)).2 rfl

theorem segment_first_quad (t x y z : ℚ) :
    quad3 (hildebrandFirst (segmentSpectrum t)) x y z =
      2 * t * (x - y) ^ 2 + 2 * segmentTail t * z ^ 2 := by
  simp [quad3, hildebrandFirst, segmentSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem segment_first_kernel (t : ℚ) :
    hildebrandFirst (segmentSpectrum t) *ᵥ ![1, 1, 0] = 0 := by
  ext i
  fin_cases i <;>
    simp [hildebrandFirst, segmentSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem segment_first_nonneg {t : ℚ} (hlo : 1 / 21 ≤ t) (hhi : t ≤ 1 / 11) (x y z : ℚ) :
    0 ≤ quad3 (hildebrandFirst (segmentSpectrum t)) x y z := by
  obtain ⟨ht, _, _, hu, _⟩ := segment_bounds hlo hhi
  rw [segment_first_quad]
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hu) (sq_nonneg _))

theorem segment_second_quad_identity (t x y z : ℚ) :
    2 * t * quad3 (hildebrandSecond (segmentSpectrum t)) x y z =
      (2 * t * (x - y) + (t - segmentTail t) * z) ^ 2 +
        t * (segmentTail t - t) * (2 * y - z) ^ 2 +
        segmentTail t * (5 * t - segmentTail t) * z ^ 2 := by
  simp [quad3, hildebrandSecond, segmentSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem segment_second_nonneg {t : ℚ} (hlo : 1 / 21 ≤ t) (hhi : t ≤ 1 / 11) (x y z : ℚ) :
    0 ≤ quad3 (hildebrandSecond (segmentSpectrum t)) x y z := by
  have hident := segment_second_quad_identity t x y z
  obtain ⟨ht0, htu, _, hu, h5⟩ := segment_bounds hlo hhi
  have ht : 0 < t := by linarith
  have hsum : 0 ≤ 2 * t * quad3 (hildebrandSecond (segmentSpectrum t)) x y z := by
    rw [hident]
    exact add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (le_of_lt ht) (by linarith)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg hu (by linarith)) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hsum (mul_pos (by norm_num) ht)

theorem segment_card_eq_second (t : ℚ) :
    cardSecond (segmentSpectrum t) = hildebrandSecond (segmentSpectrum t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cardSecond, hildebrandSecond, segmentSpectrum]

/-- A nonincreasing spectrum with `H₁`-kernel `(1,1,0)` has one large eigenvalue,
five equal middle eigenvalues, and three equal tail eigenvalues. -/
theorem hildebrandFirst_kernel_shape {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i)
    (hker : hildebrandFirst lam *ᵥ ![1, 1, 0] = 0) :
    lam 6 = lam 8 ∧ lam 7 = lam 8 ∧ lam 0 = 3 * lam 8 ∧
      lam 1 = lam 2 ∧ lam 2 = lam 3 ∧ lam 3 = lam 4 ∧ lam 4 = lam 5 := by
  have h0 := congr_fun hker 0
  have h1 := congr_fun hker 1
  have h2 := congr_fun hker 2
  simp [hildebrandFirst, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have h68 : lam 6 = lam 8 := by linarith
  have h67 : lam 7 ≤ lam 6 := hmono 6 7 (by simp)
  have h78 : lam 8 ≤ lam 7 := hmono 7 8 (by simp)
  have h76 : lam 7 = lam 8 := by linarith
  have hhead : lam 0 = 3 * lam 8 := by linarith
  have hpair : lam 1 + lam 2 = lam 4 + lam 5 := by linarith
  have h14 : lam 4 ≤ lam 1 := hmono 1 4 (by simp)
  have h25 : lam 5 ≤ lam 2 := hmono 2 5 (by simp)
  have h12 : lam 2 ≤ lam 1 := hmono 1 2 (by simp)
  have h23 : lam 3 ≤ lam 2 := hmono 2 3 (by simp)
  have h34 : lam 4 ≤ lam 3 := hmono 3 4 (by simp)
  have h45 : lam 5 ≤ lam 4 := hmono 4 5 (by simp)
  have h1eq : lam 1 = lam 4 := by
    have : 0 ≤ lam 1 - lam 4 := by linarith
    have : 0 ≤ lam 2 - lam 5 := by linarith
    linarith [hpair]
  have h2eq : lam 2 = lam 5 := by linarith [hpair, h1eq]
  exact ⟨h68, h76, hhead, by linarith, by linarith, by linarith, by linarith⟩

theorem normalized_kernel_segment {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i)
    (hker : hildebrandFirst lam *ᵥ ![1, 1, 0] = 0)
    (hsum : ∑ i : Fin 9, lam i = 1) :
    lam = segmentSpectrum (lam 8) ∧ 1 / 21 ≤ lam 8 ∧ lam 8 ≤ 1 / 11 := by
  obtain ⟨h68, h78, h0, h12, h23, h34, h45⟩ := hildebrandFirst_kernel_shape hmono hker
  have hflat1 : lam 1 = lam 5 := by linarith
  have hflat2 : lam 2 = lam 5 := by linarith
  have hflat3 : lam 3 = lam 5 := by linarith
  have hflat4 : lam 4 = lam 5 := by linarith
  have hsum' : 6 * lam 8 + 5 * lam 5 = 1 := by
    rw [sum_fin9] at hsum
    linarith
  have hu : lam 5 = segmentTail (lam 8) := by
    unfold segmentTail
    rw [eq_div_iff (by norm_num : (5 : ℚ) ≠ 0)]
    linarith
  have hle : lam 8 ≤ lam 5 := by
    simpa [h68] using hmono 5 6 (by simp)
  have hge : lam 5 ≤ 3 * lam 8 := by
    have h10 : lam 1 ≤ lam 0 := hmono 0 1 (by simp)
    simpa [h0, hflat1] using h10
  have hhi : lam 8 ≤ 1 / 11 := by
    have hdiv : 0 ≤ (1 - 11 * lam 8) / 5 := by
      have : 0 ≤ segmentTail (lam 8) - lam 8 := by linarith [hle, hu]
      simpa [segmentTail_sub_self] using this
    have : 0 ≤ 1 - 11 * lam 8 := by
      have hmul : 0 ≤ (5 : ℚ)⁻¹ * (1 - 11 * lam 8) := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact hdiv
      exact nonneg_of_mul_nonneg_right hmul (by norm_num)
    linarith
  have hlo : 1 / 21 ≤ lam 8 := by
    have hdiv : 0 ≤ (21 * lam 8 - 1) / 5 := by
      have : 0 ≤ 3 * lam 8 - segmentTail (lam 8) := by linarith [hge, hu]
      simpa [three_mul_sub_segmentTail] using this
    have : 0 ≤ 21 * lam 8 - 1 := by
      have hmul : 0 ≤ (5 : ℚ)⁻¹ * (21 * lam 8 - 1) := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact hdiv
      exact nonneg_of_mul_nonneg_right hmul (by norm_num)
    linarith
  refine ⟨?_, hlo, hhi⟩
  ext i
  fin_cases i <;> simp [segmentSpectrum, h0, h68, h78, hflat1, hflat2, hflat3, hflat4, hu]

end QuantumInformationStructures.AbsolutePptSpectrum
