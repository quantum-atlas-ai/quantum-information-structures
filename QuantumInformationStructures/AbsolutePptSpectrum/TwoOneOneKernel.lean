module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# A boundary spectrum with kernel `(2,1,1)`

The sorted spectrum `(4,4,2⁶,1)/21` lies strictly outside the Gurvits–Barnum
ball. Its squared norm is `19/147 = 1/8 + 5/1176`. On it the two Hildebrand
blocks and the question-card second block agree. Their quadratic form is
`(2/21)((x - y - z)² + (y - z)²)`, so the matrix is positive semidefinite and
its kernel is spanned by `(2,1,1)`. The vectors `(1,1,0)` and `(2,1,0)` are
not kernel vectors.

Hildebrand's theorem is the external bridge from these inequalities to
absolute PPT. This module does not formalize that bridge, a state on this
spectrum, or an entanglement witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Sorted spectrum `(4,4,2,2,2,2,2,2,1)/21`. -/
def twoOneOneSpectrum : Fin 9 → ℚ
  | 0 | 1 => 4 / 21
  | 8 => 1 / 21
  | _ => 2 / 21

theorem twoOneOneSpectrum_antitone (i j : Fin 9) (hij : i ≤ j) :
    twoOneOneSpectrum j ≤ twoOneOneSpectrum i := by
  fin_cases i <;> fin_cases j <;>
    first
      | (simp only [Fin.le_iff_val_le_val] at hij; omega)
      | norm_num [twoOneOneSpectrum]

theorem twoOneOneSpectrum_sum : ∑ i : Fin 9, twoOneOneSpectrum i = 1 := by
  rw [sum_fin9]
  simp [twoOneOneSpectrum]
  norm_num

theorem twoOneOneSpectrum_sum_sq : ∑ i : Fin 9, twoOneOneSpectrum i ^ 2 = 19 / 147 := by
  rw [sum_fin9]
  simp [twoOneOneSpectrum]
  norm_num

theorem twoOneOne_outside : 1 / 8 < ∑ i : Fin 9, twoOneOneSpectrum i ^ 2 := by
  rw [twoOneOneSpectrum_sum_sq]
  norm_num

theorem twoOneOne_gap :
    ∑ i : Fin 9, twoOneOneSpectrum i ^ 2 - 1 / 8 = 5 / 1176 := by
  rw [twoOneOneSpectrum_sum_sq]
  norm_num

/-- The leading entry is `4/21`, not the outer kernel-segment value `1/7`. -/
theorem twoOneOne_not_segment_outer : twoOneOneSpectrum 0 ≠ 1 / 7 := by
  simp [twoOneOneSpectrum]
  norm_num

theorem twoOneOne_blocks_eq :
    hildebrandFirst twoOneOneSpectrum = hildebrandSecond twoOneOneSpectrum ∧
      cardSecond twoOneOneSpectrum = hildebrandSecond twoOneOneSpectrum := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hildebrandFirst, hildebrandSecond, twoOneOneSpectrum]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cardSecond, hildebrandSecond, twoOneOneSpectrum]

theorem twoOneOne_quad (x y z : ℚ) :
    quad3 (hildebrandSecond twoOneOneSpectrum) x y z =
      (2 / 21) * ((x - y - z) ^ 2 + (y - z) ^ 2) := by
  simp [quad3, hildebrandSecond, twoOneOneSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem twoOneOne_quad_nonneg (x y z : ℚ) :
    0 ≤ quad3 (hildebrandSecond twoOneOneSpectrum) x y z := by
  rw [twoOneOne_quad]
  exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem twoOneOne_kernel :
    hildebrandSecond twoOneOneSpectrum *ᵥ ![2, 1, 1] = 0 := by
  ext i
  fin_cases i <;>
    simp [hildebrandSecond, twoOneOneSpectrum, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    norm_num

theorem twoOneOne_on_pair :
    (hildebrandSecond twoOneOneSpectrum *ᵥ ![1, 1, 0]) 1 = 2 / 21 := by
  simp [hildebrandSecond, twoOneOneSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

theorem twoOneOne_not_pair_kernel :
    hildebrandSecond twoOneOneSpectrum *ᵥ ![1, 1, 0] ≠ 0 := by
  intro h
  have := congr_fun h 1
  rw [twoOneOne_on_pair, Pi.zero_apply] at this
  norm_num at this

theorem twoOneOne_on_twoone :
    (hildebrandSecond twoOneOneSpectrum *ᵥ ![2, 1, 0]) 0 = 2 / 21 := by
  simp [hildebrandSecond, twoOneOneSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

theorem twoOneOne_not_twoone_kernel :
    hildebrandSecond twoOneOneSpectrum *ᵥ ![2, 1, 0] ≠ 0 := by
  intro h
  have := congr_fun h 0
  rw [twoOneOne_on_twoone, Pi.zero_apply] at this
  norm_num at this

end QuantumInformationStructures.AbsolutePptSpectrum
