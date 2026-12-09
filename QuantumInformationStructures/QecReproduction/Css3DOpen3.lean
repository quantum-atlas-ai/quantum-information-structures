module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# 3D open-boundary surface code: finite 3 x 2 x 2 slab

Data are the 24 edges of a cubical complex with periodic x/y directions and
open z direction. The full complex has 12 vertices, 24 edges and 24 square
faces; the vertex-edge X matrix has rank 11 and the face-edge Z matrix has
rank 12, giving `k = 24 - 11 - 12 = 1`.

This file uses an 11-row independent basis of the 12 vertex X rows and a
12-row independent basis of the 24 face Z rows. The full-complex boundary
incidence is recorded in `tools/check_open3d_surface.py` and
`3d-surface-design.md`; this Lean file proves the finite compatibility,
rank and k facts. The general open-boundary family is not claimed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def open3dHx : Matrix (Fin 11) (Fin 24) (ZMod 2) :=
  !![
  1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1;
]

def open3dHz : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  !![
  1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0;
  0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
]

def open3dHxCols : Fin 11 → Fin 24 := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩, ⟨18, by omega⟩]
def open3dHzCols : Fin 12 → Fin 24 := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩]
def open3dHxMinor : Matrix (Fin 11) (Fin 11) (ZMod 2) :=
  open3dHx.submatrix id open3dHxCols
def open3dHzMinor : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  open3dHz.submatrix id open3dHzCols

def open3dHxInv : Matrix (Fin 11) (Fin 11) (ZMod 2) :=
  !![
  0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1;
  1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
  0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1;
  1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1;
  1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
]

def open3dHzInv : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![
  0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1;
  1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1;
]

/-- Source contract for `QecReproduction.open3dHxMinor_mul_inv` with the stated hypotheses. -/
lemma open3dHxMinor_mul_inv : open3dHxMinor * open3dHxInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.open3dHzMinor_mul_inv` with the stated hypotheses. -/
lemma open3dHzMinor_mul_inv : open3dHzMinor * open3dHzInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.open3dHxMinor_rank` with the stated hypotheses. -/
lemma open3dHxMinor_rank : open3dHxMinor.rank = 11 := by
  have hdet : open3dHxMinor.det * open3dHxInv.det = 1 := by
    rw [← Matrix.det_mul, open3dHxMinor_mul_inv, Matrix.det_one]
  have hne : open3dHxMinor.det ≠ 0 := by
    intro h
    have hp : open3dHxMinor.det * open3dHxInv.det = 0 := by simp [h]
    rw [hdet] at hp
    exact one_ne_zero hp
  have hunit : IsUnit open3dHxMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hne
  calc
    open3dHxMinor.rank = Fintype.card (Fin 11) :=
      Matrix.rank_of_isUnit _ hunit
    _ = 11 := by norm_num

/-- Source contract for `QecReproduction.open3dHzMinor_rank` with the stated hypotheses. -/
lemma open3dHzMinor_rank : open3dHzMinor.rank = 12 := by
  have hdet : open3dHzMinor.det * open3dHzInv.det = 1 := by
    rw [← Matrix.det_mul, open3dHzMinor_mul_inv, Matrix.det_one]
  have hne : open3dHzMinor.det ≠ 0 := by
    intro h
    have hp : open3dHzMinor.det * open3dHzInv.det = 0 := by simp [h]
    rw [hdet] at hp
    exact one_ne_zero hp
  have hunit : IsUnit open3dHzMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hne
  calc
    open3dHzMinor.rank = Fintype.card (Fin 12) :=
      Matrix.rank_of_isUnit _ hunit
    _ = 12 := by norm_num

/-- Source contract for `QecReproduction.open3dHx_rank_ge` with the stated hypotheses. -/
lemma open3dHx_rank_ge : 11 ≤ open3dHx.rank := by
  have hle : open3dHxMinor.rank ≤ open3dHx.rank := by
    simpa [open3dHxMinor] using Matrix.rank_submatrix_le open3dHx id open3dHxCols
  rwa [open3dHxMinor_rank] at hle

/-- Source contract for `QecReproduction.open3dHx_rank` with the stated hypotheses. -/
lemma open3dHx_rank : open3dHx.rank = 11 := by
  apply le_antisymm _ open3dHx_rank_ge
  simpa using Matrix.rank_le_card_height open3dHx

/-- Source contract for `QecReproduction.open3dHz_rank_ge` with the stated hypotheses. -/
lemma open3dHz_rank_ge : 12 ≤ open3dHz.rank := by
  have hle : open3dHzMinor.rank ≤ open3dHz.rank := by
    simpa [open3dHzMinor] using Matrix.rank_submatrix_le open3dHz id open3dHzCols
  rwa [open3dHzMinor_rank] at hle

/-- Source contract for `QecReproduction.open3dHz_rank` with the stated hypotheses. -/
lemma open3dHz_rank : open3dHz.rank = 12 := by
  apply le_antisymm _ open3dHz_rank_ge
  simpa using Matrix.rank_le_card_height open3dHz

/-- Source contract for `QecReproduction.open3d_hx_hz_compat` with the stated hypotheses. -/
theorem open3d_hx_hz_compat : open3dHx * open3dHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def open3d : CssData (Fin 24) (Fin 11) (Fin 12) where
  hX := open3dHx
  hZ := open3dHz
  hcompat := open3d_hx_hz_compat

/-- Source contract for `QecReproduction.open3d_encodedQubits` with the stated hypotheses. -/
lemma open3d_encodedQubits : open3d.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 24 - open3dHx.rank - open3dHz.rank = 1
  rw [open3dHx_rank, open3dHz_rank]

end QecReproduction
