module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import QuantumInformationStructures.QecReproduction.CssToric7Compat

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
open scoped ENNReal

namespace QecReproduction

/-- Source contract for `QecReproduction.hx48Minor_eq` with the stated hypotheses. -/
lemma hx48Minor_eq : hx48Minor = toric7Hx.submatrix hx48Row hx48Col := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Source contract for `QecReproduction.hx48Minor_zero` with the stated hypotheses. -/
lemma hx48Minor_zero : ∀ i j : Fin 48, j < i → hx48Minor i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Source contract for `QecReproduction.hx48Minor_diag` with the stated hypotheses. -/
lemma hx48Minor_diag : ∀ i : Fin 48, hx48Minor i i = 1 := by
  intro i
  fin_cases i <;> decide +kernel

/-- Source contract for `QecReproduction.hx48Minor_block` with the stated hypotheses. -/
lemma hx48Minor_block : hx48Minor.BlockTriangular id := by
  intro i j hij
  exact hx48Minor_zero i j hij

/-- Source contract for `QecReproduction.hx48Minor_det` with the stated hypotheses. -/
lemma hx48Minor_det : hx48Minor.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hx48Minor_block]
  simp [hx48Minor_diag]

/-- Source contract for `QecReproduction.hx48Minor_rank` with the stated hypotheses. -/
lemma hx48Minor_rank : hx48Minor.rank = 48 := by
  have hunit : IsUnit hx48Minor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hx48Minor_det
  calc
    hx48Minor.rank = Fintype.card (Fin 48) := Matrix.rank_of_isUnit _ hunit
    _ = 48 := by norm_num

/-- Source contract for `QecReproduction.hz48Minor_eq` with the stated hypotheses. -/
lemma hz48Minor_eq : hz48Minor = toric7Hz.submatrix hz48Row hz48Col := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Source contract for `QecReproduction.hz48Minor_zero` with the stated hypotheses. -/
lemma hz48Minor_zero : ∀ i j : Fin 48, j < i → hz48Minor i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Source contract for `QecReproduction.hz48Minor_diag` with the stated hypotheses. -/
lemma hz48Minor_diag : ∀ i : Fin 48, hz48Minor i i = 1 := by
  intro i
  fin_cases i <;> decide +kernel

/-- Source contract for `QecReproduction.hz48Minor_block` with the stated hypotheses. -/
lemma hz48Minor_block : hz48Minor.BlockTriangular id := by
  intro i j hij
  exact hz48Minor_zero i j hij

/-- Source contract for `QecReproduction.hz48Minor_det` with the stated hypotheses. -/
lemma hz48Minor_det : hz48Minor.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hz48Minor_block]
  simp [hz48Minor_diag]

/-- Source contract for `QecReproduction.hz48Minor_rank` with the stated hypotheses. -/
lemma hz48Minor_rank : hz48Minor.rank = 48 := by
  have hunit : IsUnit hz48Minor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hz48Minor_det
  calc
    hz48Minor.rank = Fintype.card (Fin 48) := Matrix.rank_of_isUnit _ hunit
    _ = 48 := by norm_num

/-- Source contract for `QecReproduction.toric7Hx_rank_ge_48` with the stated hypotheses. -/
lemma toric7Hx_rank_ge_48 : 48 ≤ toric7Hx.rank := by
  have hle : hx48Minor.rank ≤ toric7Hx.rank := by
    rw [hx48Minor_eq]
    exact Matrix.rank_submatrix_le toric7Hx hx48Row hx48Col
  rwa [hx48Minor_rank] at hle

/-- Source contract for `QecReproduction.toric7Hz_rank_ge_48` with the stated hypotheses. -/
lemma toric7Hz_rank_ge_48 : 48 ≤ toric7Hz.rank := by
  have hle : hz48Minor.rank ≤ toric7Hz.rank := by
    rw [hz48Minor_eq]
    exact Matrix.rank_submatrix_le toric7Hz hz48Row hz48Col
  rwa [hz48Minor_rank] at hle


/-- Source contract for `QecReproduction.toric7Hx_row_sum` with the stated hypotheses. -/
theorem toric7Hx_row_sum : (∑ i : Fin 49, toric7Hx.row i) = 0 := by
  funext j
  fin_cases j <;> decide +kernel

/-- Source contract for `QecReproduction.toric7Hz_row_sum` with the stated hypotheses. -/
theorem toric7Hz_row_sum : (∑ i : Fin 49, toric7Hz.row i) = 0 := by
  funext j
  fin_cases j <;> decide +kernel

def toric7Hx48 : Fin 48 → (Fin 98 → ZMod 2) := fun i => toric7Hx.row i.castSucc
def toric7Hz48 : Fin 48 → (Fin 98 → ZMod 2) := fun i => toric7Hz.row i.castSucc

abbrev toric7Hx48set : Set (Fin 98 → ZMod 2) := Set.range toric7Hx48
abbrev toric7Hz48set : Set (Fin 98 → ZMod 2) := Set.range toric7Hz48

/-- Source contract for `QecReproduction.toric7Hx_row_last_mem_span` with the stated hypotheses. -/
lemma toric7Hx_row_last_mem_span :
    toric7Hx.row (Fin.last 48) ∈ Submodule.span (ZMod 2) toric7Hx48set := by
  have hsum := toric7Hx_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric7Hx.row (Fin.last 48) = ∑ i : Fin 48, toric7Hx.row i.castSucc := by
    have hna : -(∑ i : Fin 48, toric7Hx.row i.castSucc) = toric7Hx.row (Fin.last 48) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 48, toric7Hx.row i.castSucc) =
        ∑ i : Fin 48, toric7Hx.row i.castSucc := by
      funext j
      exact (by decide +kernel : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 48, toric7Hx.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toric7Hz_row_last_mem_span` with the stated hypotheses. -/
lemma toric7Hz_row_last_mem_span :
    toric7Hz.row (Fin.last 48) ∈ Submodule.span (ZMod 2) toric7Hz48set := by
  have hsum := toric7Hz_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric7Hz.row (Fin.last 48) = ∑ i : Fin 48, toric7Hz.row i.castSucc := by
    have hna : -(∑ i : Fin 48, toric7Hz.row i.castSucc) = toric7Hz.row (Fin.last 48) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 48, toric7Hz.row i.castSucc) =
        ∑ i : Fin 48, toric7Hz.row i.castSucc := by
      funext j
      exact (by decide +kernel : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 48, toric7Hz.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toric7Hx_span_eq` with the stated hypotheses. -/
lemma toric7Hx_span_eq : Submodule.span (ZMod 2) (Set.range toric7Hx.row) =
    Submodule.span (ZMod 2) toric7Hx48set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toric7Hx_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric7Hz_span_eq` with the stated hypotheses. -/
lemma toric7Hz_span_eq : Submodule.span (ZMod 2) (Set.range toric7Hz.row) =
    Submodule.span (ZMod 2) toric7Hz48set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toric7Hz_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric7Hx_rank_le_48` with the stated hypotheses. -/
lemma toric7Hx_rank_le_48 : toric7Hx.rank ≤ 48 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric7Hx_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toric7Hx48set) ≤
        (toric7Hx48set).toFinset.card := finrank_span_le_card _
    _ ≤ 48 := by
      simpa [toric7Hx48set] using (Finset.card_image_le (s := Finset.univ) (f := toric7Hx48))

/-- Source contract for `QecReproduction.toric7Hz_rank_le_48` with the stated hypotheses. -/
lemma toric7Hz_rank_le_48 : toric7Hz.rank ≤ 48 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric7Hz_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toric7Hz48set) ≤
        (toric7Hz48set).toFinset.card := finrank_span_le_card _
    _ ≤ 48 := by
      simpa [toric7Hz48set] using (Finset.card_image_le (s := Finset.univ) (f := toric7Hz48))

/-- Source contract for `QecReproduction.toric7Hx_rank` with the stated hypotheses. -/
lemma toric7Hx_rank : toric7Hx.rank = 48 :=
  le_antisymm toric7Hx_rank_le_48 toric7Hx_rank_ge_48

/-- Source contract for `QecReproduction.toric7Hz_rank` with the stated hypotheses. -/
lemma toric7Hz_rank : toric7Hz.rank = 48 :=
  le_antisymm toric7Hz_rank_le_48 toric7Hz_rank_ge_48

def toric7 : CssData (Fin 98) (Fin 49) (Fin 49) where
  hX := toric7Hx
  hZ := toric7Hz
  hcompat := toric7_compat

/-- Source contract for `QecReproduction.toric7_encodedQubits` with the stated hypotheses. -/
lemma toric7_encodedQubits : toric7.encodedQubits = 2 := by
  unfold CssData.encodedQubits
  change 98 - toric7Hx.rank - toric7Hz.rank = 2
  rw [toric7Hx_rank, toric7Hz_rank]


end QecReproduction
