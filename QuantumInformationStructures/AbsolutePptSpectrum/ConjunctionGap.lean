module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# A sorted spectrum accepted by the statement's blocks and rejected by H₂

The spectrum below is sorted, nonnegative and normalized. Its squared norm is
strictly larger than `1/8`. `hildebrandFirst` and `cardSecond` have nonnegative
principal minors, while `hildebrandSecond` takes the value `-860/100001` on
`(-5,-2,-1)`.

Thus the conjunction “both blocks of the statement are positive semidefinite”
accepts a spectrum that equation (5) of Hildebrand rejects. The spectrum is not
an absolute-PPT point, and it is not a separability witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Sorted rational spectrum separating the two conjunctions.
Numerators `(16169, 14675, 14048, 12993, 11909, 10175, 9155, 8832, 2045)`
over `100001`. -/
def gapSpectrum : Fin 9 → ℚ
  | 0 => 16169 / 100001
  | 1 => 14675 / 100001
  | 2 => 14048 / 100001
  | 3 => 12993 / 100001
  | 4 => 11909 / 100001
  | 5 => 10175 / 100001
  | 6 => 9155 / 100001
  | 7 => 8832 / 100001
  | 8 => 2045 / 100001

def minor13 (M : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  M 0 0 * M 2 2 - M 0 2 * M 2 0

def minor23 (M : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  M 1 1 * M 2 2 - M 1 2 * M 2 1

def det3 (M : Matrix (Fin 3) (Fin 3) ℚ) : ℚ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
    M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

theorem gapSpectrum_sum : ∑ i : Fin 9, gapSpectrum i = 1 := by
  rw [sum_fin9]
  simp [gapSpectrum]
  norm_num

theorem gapSpectrum_sum_sq :
    ∑ i : Fin 9, gapSpectrum i ^ 2 = 1254311719 / 10000200001 := by
  rw [sum_fin9]
  simp [gapSpectrum]
  norm_num

theorem gap_outside_gurvits_barnum :
    1 / 8 < ∑ i : Fin 9, gapSpectrum i ^ 2 := by
  rw [gapSpectrum_sum_sq]
  norm_num

theorem gapSpectrum_nonneg (i : Fin 9) : 0 ≤ gapSpectrum i := by
  fin_cases i <;> norm_num [gapSpectrum]

theorem gapSpectrum_antitone (i j : Fin 9) (hij : i ≤ j) :
    gapSpectrum j ≤ gapSpectrum i := by
  fin_cases i <;> fin_cases j <;>
    first
      | (simp only [Fin.le_iff_val_le_val] at hij; omega)
      | norm_num [gapSpectrum]

theorem gap_second_quad :
    quad3 (hildebrandSecond gapSpectrum) (-5) (-2) (-1) = -860 / 100001 := by
  simp [quad3, hildebrandSecond, gapSpectrum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

theorem gap_second_not_psd :
    quad3 (hildebrandSecond gapSpectrum) (-5) (-2) (-1) < 0 := by
  rw [gap_second_quad]
  norm_num

private theorem principal_nonneg_of_values {M : Matrix (Fin 3) (Fin 3) ℚ}
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (h22 : 0 ≤ M 2 2)
    (h12 : 0 ≤ minor12 M) (h13 : 0 ≤ minor13 M) (h23 : 0 ≤ minor23 M)
    (hdet : 0 ≤ det3 M) :
    0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 2 2 ∧ 0 ≤ minor12 M ∧ 0 ≤ minor13 M ∧
      0 ≤ minor23 M ∧ 0 ≤ det3 M :=
  ⟨h00, h11, h22, h12, h13, h23, hdet⟩

theorem gap_first_principal_minors :
    0 ≤ (hildebrandFirst gapSpectrum) 0 0 ∧
      0 ≤ (hildebrandFirst gapSpectrum) 1 1 ∧
      0 ≤ (hildebrandFirst gapSpectrum) 2 2 ∧
      0 ≤ minor12 (hildebrandFirst gapSpectrum) ∧
      0 ≤ minor13 (hildebrandFirst gapSpectrum) ∧
      0 ≤ minor23 (hildebrandFirst gapSpectrum) ∧
      0 ≤ det3 (hildebrandFirst gapSpectrum) := by
  refine principal_nonneg_of_values ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [hildebrandFirst, gapSpectrum, minor12, minor13, minor23, det3] <;> norm_num

theorem gap_card_principal_minors :
    0 ≤ (cardSecond gapSpectrum) 0 0 ∧
      0 ≤ (cardSecond gapSpectrum) 1 1 ∧
      0 ≤ (cardSecond gapSpectrum) 2 2 ∧
      0 ≤ minor12 (cardSecond gapSpectrum) ∧
      0 ≤ minor13 (cardSecond gapSpectrum) ∧
      0 ≤ minor23 (cardSecond gapSpectrum) ∧
      0 ≤ det3 (cardSecond gapSpectrum) := by
  refine principal_nonneg_of_values ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [cardSecond, gapSpectrum, minor12, minor13, minor23, det3] <;> norm_num

end QuantumInformationStructures.AbsolutePptSpectrum
