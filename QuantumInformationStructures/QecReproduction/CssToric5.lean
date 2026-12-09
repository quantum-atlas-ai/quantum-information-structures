module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Toric code L=5 as a Frozen `CssData`

Finite L=5 instance.  This file proves CSS compatibility, rank `24/24`, and
`encodedQubits = 2`.  The rank bounds use explicit 24×24 lower-triangular
minors; the 25th row is shown to lie in the span of the first 24 rows.  No
distance or decoder theorem is claimed, and qpanda's distance endpoint remains
`Claimed / Citation`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 100000

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def row50 (s : Finset (Fin 50)) : Fin 50 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def cssToric5_tx0 : Finset (Fin 50) := {0, 4, 25, 45}
def cssToric5_tx1 : Finset (Fin 50) := {0, 1, 26, 46}
def cssToric5_tx2 : Finset (Fin 50) := {1, 2, 27, 47}
def cssToric5_tx3 : Finset (Fin 50) := {2, 3, 28, 48}
def cssToric5_tx4 : Finset (Fin 50) := {3, 4, 29, 49}
def cssToric5_tx5 : Finset (Fin 50) := {5, 9, 25, 30}
def cssToric5_tx6 : Finset (Fin 50) := {5, 6, 26, 31}
def cssToric5_tx7 : Finset (Fin 50) := {6, 7, 27, 32}
def cssToric5_tx8 : Finset (Fin 50) := {7, 8, 28, 33}
def tx9 : Finset (Fin 50) := {8, 9, 29, 34}
def tx10 : Finset (Fin 50) := {10, 14, 30, 35}
def tx11 : Finset (Fin 50) := {10, 11, 31, 36}
def tx12 : Finset (Fin 50) := {11, 12, 32, 37}
def tx13 : Finset (Fin 50) := {12, 13, 33, 38}
def tx14 : Finset (Fin 50) := {13, 14, 34, 39}
def tx15 : Finset (Fin 50) := {15, 19, 35, 40}
def tx16 : Finset (Fin 50) := {15, 16, 36, 41}
def tx17 : Finset (Fin 50) := {16, 17, 37, 42}
def tx18 : Finset (Fin 50) := {17, 18, 38, 43}
def tx19 : Finset (Fin 50) := {18, 19, 39, 44}
def tx20 : Finset (Fin 50) := {20, 24, 40, 45}
def tx21 : Finset (Fin 50) := {20, 21, 41, 46}
def tx22 : Finset (Fin 50) := {21, 22, 42, 47}
def tx23 : Finset (Fin 50) := {22, 23, 43, 48}
def tx24 : Finset (Fin 50) := {23, 24, 44, 49}

def toric5Hx : Matrix (Fin 25) (Fin 50) (ZMod 2) :=
  ![row50 cssToric5_tx0, row50 cssToric5_tx1, row50 cssToric5_tx2, row50 cssToric5_tx3, row50 cssToric5_tx4, row50 cssToric5_tx5, row50 cssToric5_tx6, row50 cssToric5_tx7, row50 cssToric5_tx8, row50 tx9, row50 tx10, row50 tx11, row50 tx12, row50 tx13, row50 tx14, row50 tx15, row50 tx16, row50 tx17, row50 tx18, row50 tx19, row50 tx20, row50 tx21, row50 tx22, row50 tx23, row50 tx24]

def cssToric5_tz0 : Finset (Fin 50) := {0, 5, 25, 26}
def cssToric5_tz1 : Finset (Fin 50) := {1, 6, 26, 27}
def cssToric5_tz2 : Finset (Fin 50) := {2, 7, 27, 28}
def cssToric5_tz3 : Finset (Fin 50) := {3, 8, 28, 29}
def cssToric5_tz4 : Finset (Fin 50) := {4, 9, 25, 29}
def cssToric5_tz5 : Finset (Fin 50) := {5, 10, 30, 31}
def cssToric5_tz6 : Finset (Fin 50) := {6, 11, 31, 32}
def cssToric5_tz7 : Finset (Fin 50) := {7, 12, 32, 33}
def cssToric5_tz8 : Finset (Fin 50) := {8, 13, 33, 34}
def tz9 : Finset (Fin 50) := {9, 14, 30, 34}
def tz10 : Finset (Fin 50) := {10, 15, 35, 36}
def tz11 : Finset (Fin 50) := {11, 16, 36, 37}
def tz12 : Finset (Fin 50) := {12, 17, 37, 38}
def tz13 : Finset (Fin 50) := {13, 18, 38, 39}
def tz14 : Finset (Fin 50) := {14, 19, 35, 39}
def tz15 : Finset (Fin 50) := {15, 20, 40, 41}
def tz16 : Finset (Fin 50) := {16, 21, 41, 42}
def tz17 : Finset (Fin 50) := {17, 22, 42, 43}
def tz18 : Finset (Fin 50) := {18, 23, 43, 44}
def tz19 : Finset (Fin 50) := {19, 24, 40, 44}
def tz20 : Finset (Fin 50) := {0, 20, 45, 46}
def tz21 : Finset (Fin 50) := {1, 21, 46, 47}
def tz22 : Finset (Fin 50) := {2, 22, 47, 48}
def tz23 : Finset (Fin 50) := {3, 23, 48, 49}
def tz24 : Finset (Fin 50) := {4, 24, 45, 49}

def toric5Hz : Matrix (Fin 25) (Fin 50) (ZMod 2) :=
  ![row50 cssToric5_tz0, row50 cssToric5_tz1, row50 cssToric5_tz2, row50 cssToric5_tz3, row50 cssToric5_tz4, row50 cssToric5_tz5, row50 cssToric5_tz6, row50 cssToric5_tz7, row50 cssToric5_tz8, row50 tz9, row50 tz10, row50 tz11, row50 tz12, row50 tz13, row50 tz14, row50 tz15, row50 tz16, row50 tz17, row50 tz18, row50 tz19, row50 tz20, row50 tz21, row50 tz22, row50 tz23, row50 tz24]

/-- Source contract for `QecReproduction.toric5_compat` with the stated hypotheses. -/
theorem toric5_compat : toric5Hx * toric5Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.toric5Hx_row_sum` with the stated hypotheses. -/
theorem toric5Hx_row_sum : (∑ i : Fin 25, toric5Hx.row i) = 0 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.toric5Hz_row_sum` with the stated hypotheses. -/
theorem toric5Hz_row_sum : (∑ i : Fin 25, toric5Hz.row i) = 0 := by
  funext j
  fin_cases j <;> decide

def toric5Hx24 : Fin 24 → (Fin 50 → ZMod 2) := fun i => toric5Hx.row i.castSucc
def toric5Hz24 : Fin 24 → (Fin 50 → ZMod 2) := fun i => toric5Hz.row i.castSucc

abbrev toric5Hx24set : Set (Fin 50 → ZMod 2) := Set.range toric5Hx24
abbrev toric5Hz24set : Set (Fin 50 → ZMod 2) := Set.range toric5Hz24

/-- Source contract for `QecReproduction.toric5Hx_row_last_mem_span` with the stated hypotheses. -/
lemma toric5Hx_row_last_mem_span :
    toric5Hx.row (Fin.last 24) ∈ Submodule.span (ZMod 2) toric5Hx24set := by
  have hsum := toric5Hx_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric5Hx.row (Fin.last 24) = ∑ i : Fin 24, toric5Hx.row i.castSucc := by
    have hna : -(∑ i : Fin 24, toric5Hx.row i.castSucc) = toric5Hx.row (Fin.last 24) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 24, toric5Hx.row i.castSucc) =
        ∑ i : Fin 24, toric5Hx.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 24, toric5Hx.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toric5Hz_row_last_mem_span` with the stated hypotheses. -/
lemma toric5Hz_row_last_mem_span :
    toric5Hz.row (Fin.last 24) ∈ Submodule.span (ZMod 2) toric5Hz24set := by
  have hsum := toric5Hz_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric5Hz.row (Fin.last 24) = ∑ i : Fin 24, toric5Hz.row i.castSucc := by
    have hna : -(∑ i : Fin 24, toric5Hz.row i.castSucc) = toric5Hz.row (Fin.last 24) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 24, toric5Hz.row i.castSucc) =
        ∑ i : Fin 24, toric5Hz.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 24, toric5Hz.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toric5Hx_span_eq` with the stated hypotheses. -/
lemma toric5Hx_span_eq : Submodule.span (ZMod 2) (Set.range toric5Hx.row) =
    Submodule.span (ZMod 2) toric5Hx24set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toric5Hx_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric5Hz_span_eq` with the stated hypotheses. -/
lemma toric5Hz_span_eq : Submodule.span (ZMod 2) (Set.range toric5Hz.row) =
    Submodule.span (ZMod 2) toric5Hz24set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toric5Hz_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric5Hx_rank_le_24` with the stated hypotheses. -/
lemma toric5Hx_rank_le_24 : toric5Hx.rank ≤ 24 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric5Hx_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toric5Hx24set) ≤
        (toric5Hx24set).toFinset.card := finrank_span_le_card _
    _ ≤ 24 := by
      simpa [toric5Hx24set] using (Finset.card_image_le (s := Finset.univ) (f := toric5Hx24))

/-- Source contract for `QecReproduction.toric5Hz_rank_le_24` with the stated hypotheses. -/
lemma toric5Hz_rank_le_24 : toric5Hz.rank ≤ 24 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric5Hz_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toric5Hz24set) ≤
        (toric5Hz24set).toFinset.card := finrank_span_le_card _
    _ ≤ 24 := by
      simpa [toric5Hz24set] using (Finset.card_image_le (s := Finset.univ) (f := toric5Hz24))

def hxRows24 : Fin 24 → Fin 25 := ![14, 11, 16, 9, 8, 6, 12, 17, 22, 23, 7, 10, 5, 3, 2, 4, 0, 1, 15, 13, 18, 21, 19, 20]

def hxCols24 : Fin 24 → Fin 50 := ![13, 10, 15, 8, 7, 5, 12, 17, 21, 23, 27, 30, 25, 2, 1, 4, 0, 46, 19, 38, 18, 20, 44, 24]

def toric5HxSub : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  toric5Hx.submatrix hxRows24 hxCols24

/-- Source contract for `QecReproduction.toric5HxSub_block` with the stated hypotheses. -/
lemma toric5HxSub_block : toric5HxSub.BlockTriangular (OrderDual.toDual) := by
  intro i j hij
  have hji : i < j := hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.toric5HxSub_diag` with the stated hypotheses. -/
lemma toric5HxSub_diag : ∀ i : Fin 24, toric5HxSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.toric5HxSub_det` with the stated hypotheses. -/
lemma toric5HxSub_det : toric5HxSub.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular toric5HxSub toric5HxSub_block]
  simp [toric5HxSub_diag]

/-- Source contract for `QecReproduction.toric5HxSub_rank` with the stated hypotheses. -/
lemma toric5HxSub_rank : toric5HxSub.rank = 24 := by
  have hunit : IsUnit toric5HxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr toric5HxSub_det
  calc
    toric5HxSub.rank = Fintype.card (Fin 24) := Matrix.rank_of_isUnit _ hunit
    _ = 24 := by norm_num

/-- Source contract for `QecReproduction.toric5Hx_rank_ge_24` with the stated hypotheses. -/
lemma toric5Hx_rank_ge_24 : 24 ≤ toric5Hx.rank := by
  have hle : toric5HxSub.rank ≤ toric5Hx.rank := by
    simpa [toric5HxSub] using Matrix.rank_submatrix_le toric5Hx hxRows24 hxCols24
  rwa [toric5HxSub_rank] at hle

/-- Source contract for `QecReproduction.toric5Hx_rank` with the stated hypotheses. -/
lemma toric5Hx_rank : toric5Hx.rank = 24 :=
  le_antisymm toric5Hx_rank_le_24 toric5Hx_rank_ge_24

def hzRows24 : Fin 24 → Fin 25 := ![8, 7, 12, 14, 11, 17, 6, 0, 1, 2, 9, 16, 5, 19, 13, 21, 10, 3, 18, 15, 4, 20, 22, 23]

def hzCols24 : Fin 24 → Fin 50 := ![8, 7, 17, 14, 11, 22, 6, 0, 1, 2, 9, 21, 10, 24, 18, 46, 15, 3, 23, 20, 4, 45, 48, 49]

def toric5HzSub : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  toric5Hz.submatrix hzRows24 hzCols24

/-- Source contract for `QecReproduction.toric5HzSub_block` with the stated hypotheses. -/
lemma toric5HzSub_block : toric5HzSub.BlockTriangular (OrderDual.toDual) := by
  intro i j hij
  have hji : i < j := hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.toric5HzSub_diag` with the stated hypotheses. -/
lemma toric5HzSub_diag : ∀ i : Fin 24, toric5HzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.toric5HzSub_det` with the stated hypotheses. -/
lemma toric5HzSub_det : toric5HzSub.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular toric5HzSub toric5HzSub_block]
  simp [toric5HzSub_diag]

/-- Source contract for `QecReproduction.toric5HzSub_rank` with the stated hypotheses. -/
lemma toric5HzSub_rank : toric5HzSub.rank = 24 := by
  have hunit : IsUnit toric5HzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr toric5HzSub_det
  calc
    toric5HzSub.rank = Fintype.card (Fin 24) := Matrix.rank_of_isUnit _ hunit
    _ = 24 := by norm_num

/-- Source contract for `QecReproduction.toric5Hz_rank_ge_24` with the stated hypotheses. -/
lemma toric5Hz_rank_ge_24 : 24 ≤ toric5Hz.rank := by
  have hle : toric5HzSub.rank ≤ toric5Hz.rank := by
    simpa [toric5HzSub] using Matrix.rank_submatrix_le toric5Hz hzRows24 hzCols24
  rwa [toric5HzSub_rank] at hle

/-- Source contract for `QecReproduction.toric5Hz_rank` with the stated hypotheses. -/
lemma toric5Hz_rank : toric5Hz.rank = 24 :=
  le_antisymm toric5Hz_rank_le_24 toric5Hz_rank_ge_24

def toric5 : CssData (Fin 50) (Fin 25) (Fin 25) where
  hX := toric5Hx
  hZ := toric5Hz
  hcompat := toric5_compat

/-- Source contract for `QecReproduction.toric5_encodedQubits` with the stated hypotheses. -/
lemma toric5_encodedQubits : toric5.encodedQubits = 2 := by
  unfold CssData.encodedQubits
  change 50 - toric5Hx.rank - toric5Hz.rank = 2
  rw [toric5Hx_rank, toric5Hz_rank]

end QecReproduction
