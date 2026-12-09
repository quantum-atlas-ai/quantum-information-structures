module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# A boundary spectrum with kernel `(2,1,0)`

The sorted spectrum `(8, 4⁷, 1)/37` lies strictly outside the Gurvits–Barnum
ball. On it the two Hildebrand blocks and the question-card second block
agree. Their quadratic form is `(2/37)((x - 2y)² + 4z²)`, so the matrix is
positive semidefinite and its kernel is spanned by `(2,1,0)`. The vector
`(1,1,0)` is not a kernel vector.

Hildebrand's theorem is the external bridge from these two inequalities to
absolute PPT. This module does not formalize that bridge, absolute
separability, or an entanglement witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Sorted spectrum `(8,4,4,4,4,4,4,4,1)/37`. -/
def twoOneSpectrum : Fin 9 → ℚ
  | 0 => 8 / 37
  | 8 => 1 / 37
  | _ => 4 / 37

theorem twoOneSpectrum_antitone (i j : Fin 9) (hij : i ≤ j) :
    twoOneSpectrum j ≤ twoOneSpectrum i := by
  fin_cases i <;> fin_cases j <;>
    first
      | (simp only [Fin.le_iff_val_le_val] at hij; omega)
      | norm_num [twoOneSpectrum]

theorem twoOneSpectrum_sum : ∑ i : Fin 9, twoOneSpectrum i = 1 := by
  rw [sum_fin9]
  simp [twoOneSpectrum]
  norm_num

theorem twoOneSpectrum_sum_sq : ∑ i : Fin 9, twoOneSpectrum i ^ 2 = 177 / 1369 := by
  rw [sum_fin9]
  simp [twoOneSpectrum]
  norm_num

theorem twoOne_outside : 1 / 8 < ∑ i : Fin 9, twoOneSpectrum i ^ 2 := by
  rw [twoOneSpectrum_sum_sq]
  norm_num

theorem twoOne_gap :
    ∑ i : Fin 9, twoOneSpectrum i ^ 2 - 1 / 8 = 47 / 10952 := by
  rw [twoOneSpectrum_sum_sq]
  norm_num

/-- The tail is not flat, so this is not `(3,1⁸)/11`. -/
theorem twoOne_not_flat : twoOneSpectrum 1 ≠ twoOneSpectrum 8 := by
  simp [twoOneSpectrum]
  norm_num

/-- The leading ratio is `8`, not the kernel-segment ratio `3`. -/
theorem twoOne_not_segment_ratio : twoOneSpectrum 0 ≠ 3 * twoOneSpectrum 8 := by
  simp [twoOneSpectrum]
  norm_num

theorem twoOne_blocks_eq :
    hildebrandFirst twoOneSpectrum = hildebrandSecond twoOneSpectrum ∧
      cardSecond twoOneSpectrum = hildebrandSecond twoOneSpectrum := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hildebrandFirst, hildebrandSecond, twoOneSpectrum]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cardSecond, hildebrandSecond, twoOneSpectrum]

theorem twoOne_quad (x y z : ℚ) :
    quad3 (hildebrandSecond twoOneSpectrum) x y z =
      (2 / 37) * ((x - 2 * y) ^ 2 + 4 * z ^ 2) := by
  simp [quad3, hildebrandSecond, twoOneSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem twoOne_quad_nonneg (x y z : ℚ) :
    0 ≤ quad3 (hildebrandSecond twoOneSpectrum) x y z := by
  rw [twoOne_quad]
  exact mul_nonneg (by norm_num)
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))

theorem twoOne_kernel :
    hildebrandSecond twoOneSpectrum *ᵥ ![2, 1, 0] = 0 := by
  ext i
  fin_cases i <;>
    simp [hildebrandSecond, twoOneSpectrum, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    norm_num

theorem twoOne_pair_coord :
    (hildebrandSecond twoOneSpectrum *ᵥ ![1, 1, 0]) 0 = -2 / 37 := by
  simp [hildebrandSecond, twoOneSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

theorem twoOne_not_pair_kernel :
    hildebrandSecond twoOneSpectrum *ᵥ ![1, 1, 0] ≠ 0 := by
  intro h
  have := congr_fun h 0
  rw [twoOne_pair_coord, Pi.zero_apply] at this
  norm_num at this

end QuantumInformationStructures.AbsolutePptSpectrum
