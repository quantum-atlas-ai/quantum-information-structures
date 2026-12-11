module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Exact 3×3 Hildebrand blocks and one rational boundary spectrum

Eigenvalue index `k : Fin 9` stores `λₖ₊₁`, in nonincreasing order. The two
matrices are the `n = 3` case of Hildebrand, quant-ph/0502170, equation (5):

* `hildebrandFirst` is the block for `x₂² ≥ x₁x₃`;
* `hildebrandSecond` is the block for `x₁x₃ ≥ x₂²`.

`cardSecond` is the first matrix displayed in the question statement. It keeps the
`(1,3)` entry of `hildebrandSecond` but replaces the lower `2×2` data
`(2λ₆, λ₅ − λ₃)` by `(2λ₅, λ₆ − λ₃)`.

This module certifies arithmetic consequences of those matrices. It does not
formalize partial transposition, the unitary quantifier in absolute PPT, or
absolute separability. The open comparison `AS₃,₃ = APPT₃,₃` is untouched.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- First symmetrized Hildebrand block, equation (5), left-hand matrix. -/
def hildebrandFirst (lam : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 * lam 8, lam 7 - lam 0, lam 5 - lam 1;
     lam 7 - lam 0, 2 * lam 6, lam 4 - lam 2;
     lam 5 - lam 1, lam 4 - lam 2, 2 * lam 3]

/-- Second symmetrized Hildebrand block, equation (5), right-hand matrix. -/
def hildebrandSecond (lam : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 * lam 8, lam 7 - lam 0, lam 6 - lam 1;
     lam 7 - lam 0, 2 * lam 5, lam 4 - lam 2;
     lam 6 - lam 1, lam 4 - lam 2, 2 * lam 3]

/-- Indexing of the statement's second block: middle diagonal `2λ₅` and
coupling `λ₆ − λ₃`. -/
def cardSecond (lam : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 * lam 8, lam 7 - lam 0, lam 6 - lam 1;
     lam 7 - lam 0, 2 * lam 4, lam 5 - lam 2;
     lam 6 - lam 1, lam 5 - lam 2, 2 * lam 3]

/-- The symmetric quadratic form `vᵀ M v` on a coordinate vector `(x,y,z)`. -/
def quad3 (M : Matrix (Fin 3) (Fin 3) ℚ) (x y z : ℚ) : ℚ :=
  ![x, y, z] ⬝ᵥ M *ᵥ ![x, y, z]

/-- Leading principal `2×2` minor. -/
def minor12 (M : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Sorted spectrum `(3,1,1,1,1,1,1,1,1)/11`. -/
def boundarySpectrum : Fin 9 → ℚ
  | 0 => 3 / 11
  | _ => 1 / 11

/-- One rational step outside the LMI: `(4,1,1,1,1,1,1,1,0)/11`. -/
def exitSpectrum : Fin 9 → ℚ
  | 0 => 4 / 11
  | 8 => 0
  | _ => 1 / 11

/-- Sorted spectrum that separates the two second-block indexings. -/
def indexingSpectrum : Fin 9 → ℚ
  | 0 => 5 / 24
  | 1 | 2 | 3 | 4 => 3 / 24
  | 5 | 6 | 7 => 2 / 24
  | 8 => 1 / 24

/-- The boundary spectrum is nonnegative. -/
theorem boundarySpectrum_nonneg (i : Fin 9) : 0 ≤ boundarySpectrum i := by
  fin_cases i <;> norm_num [boundarySpectrum]

/-- Every positive index of the boundary spectrum equals `1/11`. -/
theorem boundarySpectrum_tail {i : Fin 9} (hi : i ≠ 0) : boundarySpectrum i = 1 / 11 := by
  fin_cases i <;> first | exact (hi rfl).elim | rfl

/-- The boundary spectrum is weakly decreasing. -/
theorem boundarySpectrum_antitone (i j : Fin 9) (hij : i ≤ j) :
    boundarySpectrum j ≤ boundarySpectrum i := by
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      norm_num [boundarySpectrum]
    · rw [boundarySpectrum_tail hj]
      norm_num [boundarySpectrum]
  · have hj : j ≠ 0 := by
      intro hj
      subst hj
      fin_cases i
      · exact hi rfl
      all_goals
        simp only [Fin.le_iff_val_le_val] at hij
        omega
    rw [boundarySpectrum_tail hi, boundarySpectrum_tail hj]

/-- Explicit sum of a function on `Fin 9`. -/
theorem sum_fin9 (f : Fin 9 → ℚ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
  ring

/-- The nine boundary eigenvalues sum to one. -/
theorem boundarySpectrum_sum : ∑ i : Fin 9, boundarySpectrum i = 1 := by
  rw [sum_fin9]
  simp [boundarySpectrum]
  norm_num

/-- Squared Euclidean norm of the boundary spectrum. -/
theorem boundarySpectrum_sum_sq :
    ∑ i : Fin 9, boundarySpectrum i ^ 2 = 17 / 121 := by
  rw [sum_fin9]
  simp [boundarySpectrum]
  norm_num

/-- The boundary spectrum lies strictly outside the Gurvits–Barnum ball
`∑ λᵢ² ≤ 1/8`. -/
theorem boundary_outside_gurvits_barnum :
    1 / 8 < ∑ i : Fin 9, boundarySpectrum i ^ 2 := by
  rw [boundarySpectrum_sum_sq]
  norm_num

/-- On the flat tail `λ₂ = ⋯ = λ₉`, both Hildebrand blocks and the statement's second block agree. -/
theorem blocks_agree_on_boundary :
    hildebrandFirst boundarySpectrum = hildebrandSecond boundarySpectrum ∧
      hildebrandSecond boundarySpectrum = cardSecond boundarySpectrum := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hildebrandFirst, hildebrandSecond, cardSecond, boundarySpectrum]

/-- The common boundary block. -/
theorem boundary_block_entries :
    hildebrandSecond boundarySpectrum =
      !![2 / 11, -2 / 11, 0; -2 / 11, 2 / 11, 0; 0, 0, 2 / 11] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hildebrandSecond, boundarySpectrum] <;> norm_num

/-- Sum-of-squares identity for the boundary block. -/
theorem boundary_quad (x y z : ℚ) :
    quad3 (hildebrandSecond boundarySpectrum) x y z =
      (2 / 11) * ((x - y) ^ 2 + z ^ 2) := by
  simp [quad3, hildebrandSecond, boundarySpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The boundary quadratic form is nonnegative. -/
theorem boundary_quad_nonneg (x y z : ℚ) :
    0 ≤ quad3 (hildebrandSecond boundarySpectrum) x y z := by
  rw [boundary_quad]
  exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `(1,1,0)` is a kernel vector of the boundary block. -/
theorem boundary_kernel :
    hildebrandSecond boundarySpectrum *ᵥ ![1, 1, 0] = 0 := by
  ext i
  fin_cases i <;>
    simp [hildebrandSecond, boundarySpectrum, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    norm_num

/-- The leading principal `2×2` minor of the boundary block vanishes. -/
theorem boundary_minor12 : minor12 (hildebrandSecond boundarySpectrum) = 0 := by
  simp [minor12, hildebrandSecond, boundarySpectrum]
  norm_num

/-- The determinant of the boundary block vanishes. -/
theorem boundary_det :
    hildebrandSecond boundarySpectrum 0 0 *
        (hildebrandSecond boundarySpectrum 1 1 * hildebrandSecond boundarySpectrum 2 2 -
          hildebrandSecond boundarySpectrum 1 2 * hildebrandSecond boundarySpectrum 2 1) -
      hildebrandSecond boundarySpectrum 0 1 *
        (hildebrandSecond boundarySpectrum 1 0 * hildebrandSecond boundarySpectrum 2 2 -
          hildebrandSecond boundarySpectrum 1 2 * hildebrandSecond boundarySpectrum 2 0) +
      hildebrandSecond boundarySpectrum 0 2 *
        (hildebrandSecond boundarySpectrum 1 0 * hildebrandSecond boundarySpectrum 2 1 -
          hildebrandSecond boundarySpectrum 1 1 * hildebrandSecond boundarySpectrum 2 0) = 0 := by
  simp [hildebrandSecond, boundarySpectrum]
  norm_num

/-- The exit spectrum is sorted and normalized. -/
theorem exitSpectrum_sorted_normalized :
    (∑ i : Fin 9, exitSpectrum i = 1) ∧
      ∀ i j : Fin 9, i ≤ j → exitSpectrum j ≤ exitSpectrum i := by
  constructor
  · rw [sum_fin9]
    simp [exitSpectrum]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | (simp only [Fin.le_iff_val_le_val] at hij; omega)
        | norm_num [exitSpectrum]

/-- Moving from the boundary spectrum to `exitSpectrum` makes the Hildebrand
form on the kernel vector strictly negative. -/
theorem exit_quad_on_kernel :
    quad3 (hildebrandSecond exitSpectrum) 1 1 0 = -4 / 11 := by
  simp [quad3, hildebrandSecond, exitSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  norm_num

/-- The same exit has negative leading principal minor. -/
theorem exit_minor12 : minor12 (hildebrandSecond exitSpectrum) = -9 / 121 := by
  simp [minor12, hildebrandSecond, exitSpectrum]
  norm_num

/-- The indexing witness is sorted and normalized. -/
theorem indexingSpectrum_sorted_normalized :
    (∑ i : Fin 9, indexingSpectrum i = 1) ∧
      ∀ i : Fin 9, 0 ≤ indexingSpectrum i := by
  constructor
  · rw [sum_fin9]
    simp [indexingSpectrum]
    norm_num
  · intro i
    fin_cases i <;> norm_num [indexingSpectrum]

/-- At the witness, `λ₆ = λ₇`, so the two genuine Hildebrand blocks agree. -/
theorem indexing_hildebrand_blocks_agree :
    hildebrandFirst indexingSpectrum = hildebrandSecond indexingSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hildebrandFirst, hildebrandSecond, indexingSpectrum]

/-- The genuine second block has negative leading principal minor, hence is not
positive semidefinite. -/
theorem indexing_hildebrand_minor12 :
    minor12 (hildebrandSecond indexingSpectrum) = -1 / 576 := by
  simp [minor12, hildebrandSecond, indexingSpectrum]
  norm_num

/-- Sum-of-squares identity for the statement's second block at the witness. -/
theorem indexing_card_quad (x y z : ℚ) :
    quad3 (cardSecond indexingSpectrum) x y z =
      (1 / 12) * (x - (3 / 2) * y - (1 / 2) * z) ^ 2 +
        (1 / 16) * (y - (5 / 3) * z) ^ 2 +
        (1 / 18) * z ^ 2 := by
  simp [quad3, cardSecond, indexingSpectrum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The statement's second block is positive semidefinite on this witness, by the
sum of squares above. -/
theorem indexing_card_quad_nonneg (x y z : ℚ) :
    0 ≤ quad3 (cardSecond indexingSpectrum) x y z := by
  rw [indexing_card_quad]
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

end QuantumInformationStructures.AbsolutePptSpectrum
