module

public import QuantumInformationStructures.NptWerner8.Gram
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! Positivity of the checked representative blocks over the complex field.

-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace NptWerner8

/-- The four integer matrices, interpreted as complex linear operators. -/
def complexEntries (k : Fin 4) : Matrix Word Word ℂ :=
  (entries k).map (Int.castRingHom ℂ)

/-- A representative phase block of the complex operator. -/
def block (k : Fin 4) (j : Fin 5) : Matrix (Fin (blockSize j)) (Fin (blockSize j)) ℂ :=
  (complexEntries k).submatrix (referenceWord (positiveAxis k) j)
    (referenceWord (positiveAxis k) j)

/-- The complex version of the upper triangular factor. -/
noncomputable def upperC (k : Fin 4) (j : Fin 5) :
    Matrix (Fin (blockSize j)) (Fin (blockSize j)) ℂ :=
  fun i l => upper k j i l

/-- The exact checked rational equality also holds over the complex numbers. -/
theorem block_factor (k : Fin 4) (j : Fin 5) :
    block k j = (upperC k j)ᴴ * diagonal (fun i => (pivot k j i : ℂ)) * upperC k j := by
  rw [Matrix.mul_assoc]
  ext a b
  rw [Matrix.mul_apply]
  simp only [block, complexEntries, Matrix.submatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.diagonal_mul, Matrix.conjTranspose_apply, upperC, star_ratCast]
  exact_mod_cast gram_entry k j a b

/-- The checked witnesses prove positive semidefiniteness of each representative. -/
theorem block_psd (k : Fin 4) (j : Fin 5) : (block k j).PosSemidef := by
  rw [block_factor]
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (pivot k j i : ℂ)
  rw [← Complex.ofReal_ratCast]
  exact Complex.zero_le_real.mpr (Rat.cast_nonneg.mpr (pivot_nonneg k j i))

/-- The upper triangular factors are invertible since their diagonals are all 1. -/
theorem upperC_injective (k : Fin 4) (j : Fin 5) :
    Function.Injective (upperC k j).mulVec := by
  have hT : (upperC k j).IsUpperTriangular := by
    intro i l h
    change l < i at h
    change (upper k j i l : ℂ) = 0
    rw [upper, ite_eq_right (ne_of_gt h), ite_eq_right (not_lt_of_gt h)]
    norm_num
  have hd := Matrix.det_of_isUpperTriangular hT
  rw [show (∏ i, upperC k j i i) = 1 by simp [upperC, upper]] at hd
  exact Matrix.mulVec_injective_of_det_ne_zero (hd.trans_ne one_ne_zero)

/-- The checked correction makes each representative positive definite. -/
theorem corrected_block_pd (j : Fin 5) : (block 3 j).PosDef := by
  rw [block_factor]
  apply Matrix.PosDef.conjTranspose_mul_mul_same _ (upperC_injective 3 j)
  apply Matrix.PosDef.diagonal
  intro i
  rw [← Complex.ofReal_ratCast]
  exact Complex.zero_lt_real.mpr (Rat.cast_pos.mpr (pivot_pos j i))

end NptWerner8
