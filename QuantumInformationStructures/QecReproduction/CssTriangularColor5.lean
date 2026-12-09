module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open scoped ENNReal

namespace QecReproduction

set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def cx5_0 : Finset (Fin 19) := {0, 1, 2, 3}
def cx5_1 : Finset (Fin 19) := {1, 2, 4, 5}
def cx5_2 : Finset (Fin 19) := {2, 3, 5, 6, 8, 9}
def cx5_3 : Finset (Fin 19) := {4, 5, 7, 8, 10, 11}
def cx5_4 : Finset (Fin 19) := {6, 9, 12, 13}
def cx5_5 : Finset (Fin 19) := {7, 10, 14, 15}
def cx5_6 : Finset (Fin 19) := {8, 9, 11, 12, 16, 17}
def cx5_7 : Finset (Fin 19) := {10, 11, 15, 16}
def cx5_8 : Finset (Fin 19) := {12, 13, 17, 18}

def color5row (s : Finset (Fin 19)) : Fin 19 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def color5Hx : Matrix (Fin 9) (Fin 19) (ZMod 2) :=
  ![color5row cx5_0, color5row cx5_1, color5row cx5_2, color5row cx5_3, color5row cx5_4, color5row cx5_5, color5row cx5_6, color5row cx5_7, color5row cx5_8]

def color5Hz : Matrix (Fin 9) (Fin 19) (ZMod 2) := color5Hx

/-- Source contract for `QecReproduction.color5_compat` with the stated hypotheses. -/
theorem color5_compat : color5Hx * color5Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def color5Cols : Fin 9 → Fin 19 :=
  ![0, 1, 2, 4, 6, 7, 8, 10, 12]

def color5HxSub : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  color5Hx.submatrix id color5Cols

def color5HzSub : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  color5Hz.submatrix id color5Cols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.color5HxSub_block` with the stated hypotheses. -/
lemma color5HxSub_block : color5HxSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [color5HxSub, color5Hx, color5Hz, color5Cols, color5row,
    cx5_0, cx5_1, cx5_2, cx5_3, cx5_4, cx5_5, cx5_6, cx5_7, cx5_8] <;> decide

/-- Source contract for `QecReproduction.color5HxSub_diag` with the stated hypotheses. -/
lemma color5HxSub_diag : ∀ i : Fin 9, color5HxSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.color5HxSub_det` with the stated hypotheses. -/
lemma color5HxSub_det : color5HxSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular color5HxSub_block]
  simp [color5HxSub_diag]

/-- Source contract for `QecReproduction.color5HxSub_rank` with the stated hypotheses. -/
lemma color5HxSub_rank : color5HxSub.rank = 9 := by
  have hunit : IsUnit color5HxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr color5HxSub_det
  calc
    color5HxSub.rank = Fintype.card (Fin 9) := Matrix.rank_of_isUnit _ hunit
    _ = 9 := by norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.color5HzSub_block` with the stated hypotheses. -/
lemma color5HzSub_block : color5HzSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [color5HzSub, color5Hx, color5Hz, color5Cols, color5row,
    cx5_0, cx5_1, cx5_2, cx5_3, cx5_4, cx5_5, cx5_6, cx5_7, cx5_8] <;> decide

/-- Source contract for `QecReproduction.color5HzSub_diag` with the stated hypotheses. -/
lemma color5HzSub_diag : ∀ i : Fin 9, color5HzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.color5HzSub_det` with the stated hypotheses. -/
lemma color5HzSub_det : color5HzSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular color5HzSub_block]
  simp [color5HzSub_diag]

/-- Source contract for `QecReproduction.color5HzSub_rank` with the stated hypotheses. -/
lemma color5HzSub_rank : color5HzSub.rank = 9 := by
  have hunit : IsUnit color5HzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr color5HzSub_det
  calc
    color5HzSub.rank = Fintype.card (Fin 9) := Matrix.rank_of_isUnit _ hunit
    _ = 9 := by norm_num

/-- Source contract for `QecReproduction.color5Hx_rank` with the stated hypotheses. -/
lemma color5Hx_rank : color5Hx.rank = 9 := by
  apply le_antisymm
  · exact Matrix.rank_le_height color5Hx
  · have hle : color5HxSub.rank ≤ color5Hx.rank := by
      simpa [color5HxSub] using Matrix.rank_submatrix_le color5Hx id color5Cols
    rwa [color5HxSub_rank] at hle

/-- Source contract for `QecReproduction.color5Hz_rank` with the stated hypotheses. -/
lemma color5Hz_rank : color5Hz.rank = 9 := by
  apply le_antisymm
  · exact Matrix.rank_le_height color5Hz
  · have hle : color5HzSub.rank ≤ color5Hz.rank := by
      simpa [color5HzSub] using Matrix.rank_submatrix_le color5Hz id color5Cols
    rwa [color5HzSub_rank] at hle

def color5 : CssData (Fin 19) (Fin 9) (Fin 9) where
  hX := color5Hx
  hZ := color5Hz
  hcompat := color5_compat

/-- Source contract for `QecReproduction.color5_encodedQubits` with the stated hypotheses. -/
lemma color5_encodedQubits : color5.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 19 - color5Hx.rank - color5Hz.rank = 1
  rw [color5Hx_rank, color5Hz_rank]

end QecReproduction
