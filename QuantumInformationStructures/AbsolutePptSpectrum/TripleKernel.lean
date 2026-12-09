module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# The singular direction `(1,1,1)` stays on the Gurvits–Barnum sphere

If a nonincreasing spectrum makes `hildebrandSecond` vanish on `(1,1,1)`,
the spectrum has the shape three copies of `2c` and six copies of `c`.
Normalization forces `c = 1/12` and squared norm `1/8`. This direction is
therefore not a source of sorted boundary spectra strictly outside the
Gurvits–Barnum ball. It is distinct from the kernel `(1,1,0)`.

The module does not formalize absolute PPT, absolute separability, or an
entanglement witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

theorem h2_triple_coord (lam : Fin 9 → ℚ) :
    (hildebrandSecond lam *ᵥ ![1, 1, 1]) 0 =
      2 * lam 8 + lam 7 + lam 6 - lam 0 - lam 1 ∧
    (hildebrandSecond lam *ᵥ ![1, 1, 1]) 1 =
      lam 7 + 2 * lam 5 + lam 4 - lam 0 - lam 2 ∧
    (hildebrandSecond lam *ᵥ ![1, 1, 1]) 2 =
      lam 6 + lam 4 + 2 * lam 3 - lam 1 - lam 2 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [hildebrandSecond, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- A nonincreasing spectrum with `H₂`-kernel vector `(1,1,1)` is constant on
two levels: `λ₁ = λ₂ = λ₃ = 2λ₆` and `λ₄ = ⋯ = λ₉ = λ₆`. -/
theorem h2_triple_shape {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i)
    (hker : hildebrandSecond lam *ᵥ ![1, 1, 1] = 0) :
    lam 0 = 2 * lam 5 ∧ lam 1 = 2 * lam 5 ∧ lam 2 = 2 * lam 5 ∧
      lam 3 = lam 5 ∧ lam 4 = lam 5 ∧ lam 6 = lam 5 ∧ lam 7 = lam 5 ∧
      lam 8 = lam 5 := by
  have hcoords := h2_triple_coord lam
  have h0 : 2 * lam 8 + lam 7 + lam 6 - lam 0 - lam 1 = 0 := by
    have h := congr_fun hker 0
    simp only [Pi.zero_apply] at h
    linarith [hcoords.1, h]
  have h1 : lam 7 + 2 * lam 5 + lam 4 - lam 0 - lam 2 = 0 := by
    have h := congr_fun hker 1
    simp only [Pi.zero_apply] at h
    linarith [hcoords.2.1, h]
  have h2 : lam 6 + lam 4 + 2 * lam 3 - lam 1 - lam 2 = 0 := by
    have h := congr_fun hker 2
    simp only [Pi.zero_apply] at h
    linarith [hcoords.2.2, h]
  have expr0 : lam 0 = lam 8 + lam 7 + lam 5 - lam 3 := by linarith
  have expr1 : lam 1 = lam 8 + lam 6 + lam 3 - lam 5 := by linarith
  have expr2 : lam 2 = lam 5 + lam 4 + lam 3 - lam 8 := by linarith
  have h12 : lam 2 ≤ lam 1 := hmono 1 2 (by simp)
  have h86 : lam 8 ≤ lam 6 := hmono 6 8 (by simp)
  have h65 : lam 6 ≤ lam 5 := hmono 5 6 (by simp)
  have h45 : lam 5 ≤ lam 4 := hmono 4 5 (by simp)
  have hA : 0 ≤ 3 * lam 6 - (2 * lam 8 + lam 6) := by linarith [h86]
  have hnonneg : 0 ≤ lam 5 - lam 6 := by linarith [h65]
  have hMid : 0 ≤ 3 * lam 5 - 3 * lam 6 := by
    have := mul_nonneg (show (0 : ℚ) ≤ 3 by norm_num) hnonneg
    linarith
  have hC : 0 ≤ 2 * lam 5 + lam 4 - 3 * lam 5 := by linarith [h45]
  have hrev : 0 ≤ 2 * lam 8 + lam 6 - (2 * lam 5 + lam 4) := by
    linarith [expr1, expr2, h12]
  have hgap : 0 ≤ 2 * lam 5 + lam 4 - (2 * lam 8 + lam 6) := by
    linarith [hA, hMid, hC]
  have heq : 2 * lam 8 + lam 6 = 2 * lam 5 + lam 4 := by linarith [hrev, hgap]
  have hA0 : 2 * lam 8 + lam 6 = 3 * lam 6 := by linarith [hA, hMid, hC, heq]
  have hM0 : 3 * lam 6 = 3 * lam 5 := by linarith [hA, hMid, hC, heq]
  have hC0 : 3 * lam 5 = 2 * lam 5 + lam 4 := by linarith [hA, hMid, hC, heq]
  have h65eq : lam 6 = lam 5 := by linarith [hM0]
  have h45eq : lam 4 = lam 5 := by linarith [hC0]
  have h8eq : lam 8 = lam 5 := by linarith [hA0, h65eq]
  have h7eq : lam 7 = lam 5 := by
    have hlo := hmono 7 8 (by simp)
    have hhi := hmono 6 7 (by simp)
    linarith [h8eq, h65eq]
  have hexpr0 : lam 0 = 3 * lam 5 - lam 3 := by
    linarith [expr0, h8eq, h7eq, h65eq]
  have hexpr1 : lam 1 = lam 3 + lam 5 := by linarith [expr1, h8eq, h65eq]
  have h01 : lam 1 ≤ lam 0 := hmono 0 1 (by simp)
  have h3le : lam 3 ≤ lam 5 := by linarith [hexpr0, hexpr1, h01]
  have h3ge : lam 5 ≤ lam 3 := by
    have := hmono 3 4 (by simp)
    linarith [h45eq]
  have h3eq : lam 3 = lam 5 := by linarith [h3le, h3ge]
  refine ⟨?_, ?_, ?_, h3eq, h45eq, h65eq, h7eq, h8eq⟩
  · linarith [hexpr0, h3eq]
  · linarith [hexpr1, h3eq]
  · linarith [expr2, h45eq, h3eq, h8eq]

/-- Normalized, the same kernel condition is the sphere spectrum of three
`1/6` and six `1/12`, with squared norm `1/8`. -/
theorem h2_triple_on_sphere {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i)
    (hsum : ∑ i : Fin 9, lam i = 1)
    (hker : hildebrandSecond lam *ᵥ ![1, 1, 1] = 0) :
    lam 5 = 1 / 12 ∧ lam 0 = 1 / 6 ∧ ∑ i : Fin 9, lam i ^ 2 = 1 / 8 := by
  obtain ⟨h0, h1, h2, h3, h4, h6, h7, h8⟩ := h2_triple_shape hmono hker
  have htrace : 12 * lam 5 = 1 := by
    rw [sum_fin9] at hsum
    linarith
  have hc : lam 5 = 1 / 12 := by linarith
  have hhead : lam 0 = 1 / 6 := by linarith [h0, hc]
  have hsq : ∑ i : Fin 9, lam i ^ 2 = 18 * lam 5 ^ 2 := by
    rw [sum_fin9, h0, h1, h2, h3, h4, h6, h7, h8]
    ring
  have hss : ∑ i : Fin 9, lam i ^ 2 = 1 / 8 := by
    rw [hsq, hc]
    norm_num
  exact ⟨hc, hhead, hss⟩

/-- The normalized spectrum forced by the kernel `(1,1,1)`. -/
def tripleSpectrum : Fin 9 → ℚ
  | 0 | 1 | 2 => 1 / 6
  | _ => 1 / 12

theorem tripleSpectrum_antitone (i j : Fin 9) (hij : i ≤ j) :
    tripleSpectrum j ≤ tripleSpectrum i := by
  fin_cases i <;> fin_cases j <;>
    first
      | (simp only [Fin.le_iff_val_le_val] at hij; omega)
      | norm_num [tripleSpectrum]

theorem tripleSpectrum_sum : ∑ i : Fin 9, tripleSpectrum i = 1 := by
  rw [sum_fin9]
  simp [tripleSpectrum]
  norm_num

theorem tripleSpectrum_sum_sq : ∑ i : Fin 9, tripleSpectrum i ^ 2 = 1 / 8 := by
  rw [sum_fin9]
  simp [tripleSpectrum]
  norm_num

theorem triple_quad (x y z : ℚ) :
    quad3 (hildebrandSecond tripleSpectrum) x y z =
      (1 / 12) * ((x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2) := by
  simp [quad3, hildebrandSecond, tripleSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem triple_quad_nonneg (x y z : ℚ) :
    0 ≤ quad3 (hildebrandSecond tripleSpectrum) x y z := by
  rw [triple_quad]
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem triple_kernel :
    hildebrandSecond tripleSpectrum *ᵥ ![1, 1, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [hildebrandSecond, tripleSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

theorem triple_blocks_eq :
    hildebrandFirst tripleSpectrum = hildebrandSecond tripleSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hildebrandFirst, hildebrandSecond, tripleSpectrum]

theorem triple_pair_coord :
    (hildebrandSecond tripleSpectrum *ᵥ ![1, 1, 0]) 2 = -1 / 6 := by
  simp [hildebrandSecond, tripleSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- `(1,1,0)` is not the kernel direction of this spectrum. -/
theorem triple_not_pair_kernel :
    hildebrandSecond tripleSpectrum *ᵥ ![1, 1, 0] ≠ 0 := by
  intro h
  have := congr_fun h 2
  rw [triple_pair_coord, Pi.zero_apply] at this
  norm_num at this

end QuantumInformationStructures.AbsolutePptSpectrum
