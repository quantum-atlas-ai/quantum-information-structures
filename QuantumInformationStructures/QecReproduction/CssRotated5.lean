module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Rotated surface code d=5 as a Frozen `CssData`

Finite d=5 instance.  This file proves CSS compatibility, full row rank
`12/12`, and `encodedQubits = 1` via a 6+6 block-triangular minor.  It does
not prove the distance: the catalog distance remains a qpanda citation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def rotated5Hx : Matrix (Fin 12) (Fin 25) (ZMod 2) :=
!![
  1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0
]

def rotated5Hz : Matrix (Fin 12) (Fin 25) (ZMod 2) :=
!![
  0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0;
  1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1
]

/-- Source contract for `QecReproduction.rotated5_compat` with the stated hypotheses. -/
theorem rotated5_compat : rotated5Hx * rotated5Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def hxRow : Fin 12 → Fin 12 := ![5, 6, 7, 8, 9, 11, 0, 1, 2, 3, 4, 10]
def hxCol : Fin 12 → Fin 25 := ![4, 17, 18, 19, 20, 21, 0, 2, 5, 6, 8, 10]
def cssRotated5_hxMinor : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  rotated5Hx.submatrix hxRow hxCol

def hxAC : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  0, 1, 1, 0, 0, 0;
  0, 1, 0, 0, 0, 1;
  0, 0, 1, 1, 0, 0;
  1, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0
]

def hxAD : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0
]

def hxBD : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  1, 0, 1, 1, 0, 0;
  0, 1, 0, 0, 1, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1;
  0, 0, 1, 0, 0, 1
]

def hxBlock : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (ZMod 2) :=
  Matrix.fromBlocks hxAC hxAD 0 hxBD

/-- Source contract for `QecReproduction.hxMinor_eq_block` with the stated hypotheses. -/
lemma hxMinor_eq_block :
    cssRotated5_hxMinor = Matrix.reindex finSumFinEquiv finSumFinEquiv hxBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hxAC_det` with the stated hypotheses. -/
lemma hxAC_det : hxAC.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hxBD_det` with the stated hypotheses. -/
lemma hxBD_det : hxBD.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.hxBlock_det` with the stated hypotheses. -/
lemma hxBlock_det : hxBlock.det ≠ 0 := by
  rw [hxBlock, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hxAC_det hxBD_det

/-- Source contract for `QecReproduction.hxMinor_det` with the stated hypotheses. -/
lemma hxMinor_det : cssRotated5_hxMinor.det ≠ 0 := by
  rw [hxMinor_eq_block, Matrix.det_reindex_self]
  exact hxBlock_det

/-- Source contract for `QecReproduction.cssRotated5_hxMinor_rank` with the stated hypotheses. -/
lemma cssRotated5_hxMinor_rank : cssRotated5_hxMinor.rank = 12 := by
  rw [hxMinor_eq_block, Matrix.rank_reindex]
  have hunit : IsUnit hxBlock := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hxBlock_det
  calc
    hxBlock.rank = Fintype.card (Fin 6 ⊕ Fin 6) := Matrix.rank_of_isUnit _ hunit
    _ = 12 := by simp

/-- Source contract for `QecReproduction.rotated5Hx_rank` with the stated hypotheses. -/
lemma rotated5Hx_rank : rotated5Hx.rank = 12 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rotated5Hx
  · have hle : cssRotated5_hxMinor.rank ≤ rotated5Hx.rank := by
      simpa [cssRotated5_hxMinor] using Matrix.rank_submatrix_le rotated5Hx hxRow hxCol
    rwa [cssRotated5_hxMinor_rank] at hle

def hzRow : Fin 12 → Fin 12 := ![5, 6, 7, 8, 10, 11, 0, 1, 2, 3, 4, 9]
def hzCol : Fin 12 → Fin 25 := ![0, 14, 15, 18, 21, 23, 1, 2, 3, 5, 7, 11]
def cssRotated5_hzMinor : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  rotated5Hz.submatrix hzRow hzCol

def hzAC : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  0, 1, 0, 1, 0, 0;
  0, 0, 1, 0, 1, 0;
  0, 0, 0, 1, 0, 1;
  1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1
]

def hzAD : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0
]

def hzBD : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
!![
  1, 1, 0, 0, 1, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 1;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1;
  0, 1, 1, 0, 0, 0
]

def hzBlock : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) (ZMod 2) :=
  Matrix.fromBlocks hzAC hzAD 0 hzBD

/-- Source contract for `QecReproduction.hzMinor_eq_block` with the stated hypotheses. -/
lemma hzMinor_eq_block :
    cssRotated5_hzMinor = Matrix.reindex finSumFinEquiv finSumFinEquiv hzBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hzAC_det` with the stated hypotheses. -/
lemma hzAC_det : hzAC.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hzBD_det` with the stated hypotheses. -/
lemma hzBD_det : hzBD.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.hzBlock_det` with the stated hypotheses. -/
lemma hzBlock_det : hzBlock.det ≠ 0 := by
  rw [hzBlock, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hzAC_det hzBD_det

/-- Source contract for `QecReproduction.hzMinor_det` with the stated hypotheses. -/
lemma hzMinor_det : cssRotated5_hzMinor.det ≠ 0 := by
  rw [hzMinor_eq_block, Matrix.det_reindex_self]
  exact hzBlock_det

/-- Source contract for `QecReproduction.cssRotated5_hzMinor_rank` with the stated hypotheses. -/
lemma cssRotated5_hzMinor_rank : cssRotated5_hzMinor.rank = 12 := by
  rw [hzMinor_eq_block, Matrix.rank_reindex]
  have hunit : IsUnit hzBlock := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hzBlock_det
  calc
    hzBlock.rank = Fintype.card (Fin 6 ⊕ Fin 6) := Matrix.rank_of_isUnit _ hunit
    _ = 12 := by simp

/-- Source contract for `QecReproduction.rotated5Hz_rank` with the stated hypotheses. -/
lemma rotated5Hz_rank : rotated5Hz.rank = 12 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rotated5Hz
  · have hle : cssRotated5_hzMinor.rank ≤ rotated5Hz.rank := by
      simpa [cssRotated5_hzMinor] using Matrix.rank_submatrix_le rotated5Hz hzRow hzCol
    rwa [cssRotated5_hzMinor_rank] at hle

def rotated5 : CssData (Fin 25) (Fin 12) (Fin 12) where
  hX := rotated5Hx
  hZ := rotated5Hz
  hcompat := rotated5_compat

/-- Source contract for `QecReproduction.rotated5_encodedQubits` with the stated hypotheses. -/
lemma rotated5_encodedQubits : rotated5.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 25 - rotated5Hx.rank - rotated5Hz.rank = 1
  rw [rotated5Hx_rank, rotated5Hz_rank]

end QecReproduction
