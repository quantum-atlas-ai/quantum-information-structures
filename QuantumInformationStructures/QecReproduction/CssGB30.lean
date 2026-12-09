module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Pinnacle gb30 `[[30,8,4]]` as a Frozen `CssData` (finite algebra and distance)

This file constructs the qpanda `make_pinnacle_gb("gb30")` CSS table as a
Frozen `CssData` and proves:

* `Hx * Hzᵀ = 0`;
* explicit row ranks `11/11`;
* `k = 30 - 11 - 11 = 8`;
* no nonzero kernel vector of weight at most three exists for either check
  matrix (all columns have odd weight three, are distinct, and any three-column
  sum has odd total parity);
* `cssDistance gb30 = 4`, with an explicit weight-4 logical witness.

This is a finite-instance proof, not a general Pinnacle-family theorem.  The
qpanda catalog endpoint remains `Claimed / Citation` (`arXiv:2602.11457v2`
Table I); the separate qec_repro certificate records the same finite
weight-4 witness and now records this Lean distance evidence explicitly.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def ghx0 : Finset (Fin 30) := {0, 6, 13, 15, 16, 19}
def ghx1 : Finset (Fin 30) := {1, 7, 14, 16, 17, 20}
def ghx2 : Finset (Fin 30) := {0, 2, 8, 17, 18, 21}
def ghx3 : Finset (Fin 30) := {1, 3, 9, 18, 19, 22}
def ghx4 : Finset (Fin 30) := {2, 4, 10, 19, 20, 23}
def ghx5 : Finset (Fin 30) := {3, 5, 11, 20, 21, 24}
def ghx6 : Finset (Fin 30) := {4, 6, 12, 21, 22, 25}
def ghx7 : Finset (Fin 30) := {5, 7, 13, 22, 23, 26}
def ghx8 : Finset (Fin 30) := {6, 8, 14, 23, 24, 27}
def ghx9 : Finset (Fin 30) := {0, 7, 9, 24, 25, 28}
def ghx10 : Finset (Fin 30) := {1, 8, 10, 25, 26, 29}
def ghx11 : Finset (Fin 30) := {2, 9, 11, 15, 26, 27}
def ghx12 : Finset (Fin 30) := {3, 10, 12, 16, 27, 28}
def ghx13 : Finset (Fin 30) := {4, 11, 13, 17, 28, 29}
def ghx14 : Finset (Fin 30) := {5, 12, 14, 15, 18, 29}

def ghz0 : Finset (Fin 30) := {0, 11, 14, 15, 17, 24}
def ghz1 : Finset (Fin 30) := {0, 1, 12, 16, 18, 25}
def ghz2 : Finset (Fin 30) := {1, 2, 13, 17, 19, 26}
def ghz3 : Finset (Fin 30) := {2, 3, 14, 18, 20, 27}
def ghz4 : Finset (Fin 30) := {0, 3, 4, 19, 21, 28}
def ghz5 : Finset (Fin 30) := {1, 4, 5, 20, 22, 29}
def ghz6 : Finset (Fin 30) := {2, 5, 6, 15, 21, 23}
def ghz7 : Finset (Fin 30) := {3, 6, 7, 16, 22, 24}
def ghz8 : Finset (Fin 30) := {4, 7, 8, 17, 23, 25}
def ghz9 : Finset (Fin 30) := {5, 8, 9, 18, 24, 26}
def ghz10 : Finset (Fin 30) := {6, 9, 10, 19, 25, 27}
def ghz11 : Finset (Fin 30) := {7, 10, 11, 20, 26, 28}
def ghz12 : Finset (Fin 30) := {8, 11, 12, 21, 27, 29}
def ghz13 : Finset (Fin 30) := {9, 12, 13, 15, 22, 28}
def ghz14 : Finset (Fin 30) := {10, 13, 14, 16, 23, 29}

def grow (s : Finset (Fin 30)) : Fin 30 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def gb30Hx : Matrix (Fin 15) (Fin 30) (ZMod 2) :=
  ![grow ghx0, grow ghx1, grow ghx2, grow ghx3, grow ghx4,
    grow ghx5, grow ghx6, grow ghx7, grow ghx8, grow ghx9,
    grow ghx10, grow ghx11, grow ghx12, grow ghx13, grow ghx14]

def gb30Hz : Matrix (Fin 15) (Fin 30) (ZMod 2) :=
  ![grow ghz0, grow ghz1, grow ghz2, grow ghz3, grow ghz4,
    grow ghz5, grow ghz6, grow ghz7, grow ghz8, grow ghz9,
    grow ghz10, grow ghz11, grow ghz12, grow ghz13, grow ghz14]

/-- Source contract for `QecReproduction.gb30_compat` with the stated hypotheses. -/
theorem gb30_compat : gb30Hx * gb30Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def gb30 : CssData (Fin 30) (Fin 15) (Fin 15) where
  hX := gb30Hx
  hZ := gb30Hz
  hcompat := gb30_compat

example : gb30.numQubits = 30 := rfl

/-! ## Rank 11/11

Rows 0..10 are independent.  Rows 11..14 are explicit GF(2) combinations of
those eleven rows, so the row span has rank at most 11.  Explicit 11x11
invertible minors give the matching lower bound.
-/

def gbHx11 : Fin 11 → (Fin 30 → ZMod 2) :=
  fun i => gb30Hx.row (Fin.castLE (by decide : 11 ≤ 15) i)
def gbHz11 : Fin 11 → (Fin 30 → ZMod 2) :=
  fun i => gb30Hz.row (Fin.castLE (by decide : 11 ≤ 15) i)

abbrev gbHx11set : Set (Fin 30 → ZMod 2) := Set.range gbHx11
abbrev gbHz11set : Set (Fin 30 → ZMod 2) := Set.range gbHz11

/-- Source contract for `QecReproduction.gbHx_row11` with the stated hypotheses. -/
lemma gbHx_row11 :
    gb30Hx.row (11 : Fin 15) =
      gb30Hx.row 0 + gb30Hx.row 1 + gb30Hx.row 2 + gb30Hx.row 3 +
      gb30Hx.row 5 + gb30Hx.row 7 + gb30Hx.row 8 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHx_row12` with the stated hypotheses. -/
lemma gbHx_row12 :
    gb30Hx.row (12 : Fin 15) =
      gb30Hx.row 1 + gb30Hx.row 2 + gb30Hx.row 3 + gb30Hx.row 4 +
      gb30Hx.row 6 + gb30Hx.row 8 + gb30Hx.row 9 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHx_row13` with the stated hypotheses. -/
lemma gbHx_row13 :
    gb30Hx.row (13 : Fin 15) =
      gb30Hx.row 2 + gb30Hx.row 3 + gb30Hx.row 4 + gb30Hx.row 5 +
      gb30Hx.row 7 + gb30Hx.row 9 + gb30Hx.row 10 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHx_row14` with the stated hypotheses. -/
lemma gbHx_row14 :
    gb30Hx.row (14 : Fin 15) =
      gb30Hx.row 0 + gb30Hx.row 1 + gb30Hx.row 2 + gb30Hx.row 4 +
      gb30Hx.row 6 + gb30Hx.row 7 + gb30Hx.row 10 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHz_row11` with the stated hypotheses. -/
lemma gbHz_row11 :
    gb30Hz.row (11 : Fin 15) =
      gb30Hz.row 0 + gb30Hz.row 3 + gb30Hz.row 4 + gb30Hz.row 6 +
      gb30Hz.row 8 + gb30Hz.row 9 + gb30Hz.row 10 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHz_row12` with the stated hypotheses. -/
lemma gbHz_row12 :
    gb30Hz.row (12 : Fin 15) =
      gb30Hz.row 0 + gb30Hz.row 1 + gb30Hz.row 3 + gb30Hz.row 5 +
      gb30Hz.row 6 + gb30Hz.row 7 + gb30Hz.row 8 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHz_row13` with the stated hypotheses. -/
lemma gbHz_row13 :
    gb30Hz.row (13 : Fin 15) =
      gb30Hz.row 1 + gb30Hz.row 2 + gb30Hz.row 4 + gb30Hz.row 6 +
      gb30Hz.row 7 + gb30Hz.row 8 + gb30Hz.row 9 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHz_row14` with the stated hypotheses. -/
lemma gbHz_row14 :
    gb30Hz.row (14 : Fin 15) =
      gb30Hz.row 2 + gb30Hz.row 3 + gb30Hz.row 5 + gb30Hz.row 7 +
      gb30Hz.row 8 + gb30Hz.row 9 + gb30Hz.row 10 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gbHx11_subset` with the stated hypotheses. -/
lemma gbHx11_subset (i : Fin 11) : gbHx11 i ∈ gbHx11set := ⟨i, rfl⟩
/-- Source contract for `QecReproduction.gbHz11_subset` with the stated hypotheses. -/
lemma gbHz11_subset (i : Fin 11) : gbHz11 i ∈ gbHz11set := ⟨i, rfl⟩

/-- Source contract for `QecReproduction.gbHx_row_mem_span` with the stated hypotheses. -/
lemma gbHx_row_mem_span (i : Fin 15) :
    gb30Hx.row i ∈ Submodule.span (ZMod 2) gbHx11set := by
  fin_cases i
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩
  · exact Submodule.subset_span ⟨9, rfl⟩
  · exact Submodule.subset_span ⟨10, rfl⟩
  · change gb30Hx.row (11 : Fin 15) ∈ Submodule.span (ZMod 2) gbHx11set
    rw [gbHx_row11]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
  · change gb30Hx.row (12 : Fin 15) ∈ Submodule.span (ZMod 2) gbHx11set
    rw [gbHx_row12]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
    · exact Submodule.subset_span ⟨9, rfl⟩
  · change gb30Hx.row (13 : Fin 15) ∈ Submodule.span (ZMod 2) gbHx11set
    rw [gbHx_row13]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨9, rfl⟩
    · exact Submodule.subset_span ⟨10, rfl⟩
  · change gb30Hx.row (14 : Fin 15) ∈ Submodule.span (ZMod 2) gbHx11set
    rw [gbHx_row14]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨10, rfl⟩

/-- Source contract for `QecReproduction.gbHz_row_mem_span` with the stated hypotheses. -/
lemma gbHz_row_mem_span (i : Fin 15) :
    gb30Hz.row i ∈ Submodule.span (ZMod 2) gbHz11set := by
  fin_cases i
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩
  · exact Submodule.subset_span ⟨9, rfl⟩
  · exact Submodule.subset_span ⟨10, rfl⟩
  · change gb30Hz.row (11 : Fin 15) ∈ Submodule.span (ZMod 2) gbHz11set
    rw [gbHz_row11]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
    · exact Submodule.subset_span ⟨9, rfl⟩
    · exact Submodule.subset_span ⟨10, rfl⟩
  · change gb30Hz.row (12 : Fin 15) ∈ Submodule.span (ZMod 2) gbHz11set
    rw [gbHz_row12]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
  · change gb30Hz.row (13 : Fin 15) ∈ Submodule.span (ZMod 2) gbHz11set
    rw [gbHz_row13]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
    · exact Submodule.subset_span ⟨9, rfl⟩
  · change gb30Hz.row (14 : Fin 15) ∈ Submodule.span (ZMod 2) gbHz11set
    rw [gbHz_row14]
    repeat apply Submodule.add_mem
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
    · exact Submodule.subset_span ⟨8, rfl⟩
    · exact Submodule.subset_span ⟨9, rfl⟩
    · exact Submodule.subset_span ⟨10, rfl⟩

/-- Source contract for `QecReproduction.gb30Hx_span_eq` with the stated hypotheses. -/
lemma gb30Hx_span_eq : Submodule.span (ZMod 2) (Set.range gb30Hx.row) =
    Submodule.span (ZMod 2) gbHx11set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    exact gbHx_row_mem_span i
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (by decide : 11 ≤ 15) i, rfl⟩

/-- Source contract for `QecReproduction.gb30Hz_span_eq` with the stated hypotheses. -/
lemma gb30Hz_span_eq : Submodule.span (ZMod 2) (Set.range gb30Hz.row) =
    Submodule.span (ZMod 2) gbHz11set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    exact gbHz_row_mem_span i
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (by decide : 11 ≤ 15) i, rfl⟩

/-- Source contract for `QecReproduction.gb30Hx_rank_le_eleven` with the stated hypotheses. -/
lemma gb30Hx_rank_le_eleven : gb30Hx.rank ≤ 11 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [gb30Hx_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) gbHx11set) ≤
        (gbHx11set).toFinset.card := finrank_span_le_card _
    _ ≤ 11 := by
      simpa [gbHx11set] using (Finset.card_image_le (s := Finset.univ) (f := gbHx11))

/-- Source contract for `QecReproduction.gb30Hz_rank_le_eleven` with the stated hypotheses. -/
lemma gb30Hz_rank_le_eleven : gb30Hz.rank ≤ 11 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [gb30Hz_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) gbHz11set) ≤
        (gbHz11set).toFinset.card := finrank_span_le_card _
    _ ≤ 11 := by
      simpa [gbHz11set] using (Finset.card_image_le (s := Finset.univ) (f := gbHz11))

def gbHxRows11 : Fin 11 → Fin 15
  | 0 => 5 | 1 => 3 | 2 => 7 | 3 => 9 | 4 => 1 | 5 => 10
  | 6 => 4 | 7 => 2 | 8 => 0 | 9 => 6 | 10 => 8

def gbHxCols11 : Fin 11 → Fin 30
  | 0 => 11 | 1 => 3 | 2 => 5 | 3 => 9 | 4 => 7 | 5 => 1
  | 6 => 10 | 7 => 2 | 8 => 0 | 9 => 4 | 10 => 6

def gbHzRows11 : Fin 11 → Fin 15
  | 0 => 10 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 6 | 5 => 5
  | 6 => 4 | 7 => 3 | 8 => 2 | 9 => 1 | 10 => 0

def gbHzCols11 : Fin 11 → Fin 30
  | 0 => 10 | 1 => 9 | 2 => 8 | 3 => 7 | 4 => 6 | 5 => 5
  | 6 => 4 | 7 => 3 | 8 => 2 | 9 => 1 | 10 => 0

def gbHxSub : Matrix (Fin 11) (Fin 11) (ZMod 2) :=
  gb30Hx.submatrix gbHxRows11 gbHxCols11

def gbHzSub : Matrix (Fin 11) (Fin 11) (ZMod 2) :=
  gb30Hz.submatrix gbHzRows11 gbHzCols11

/-- Source contract for `QecReproduction.gbHxSub_block` with the stated hypotheses. -/
lemma gbHxSub_block : gbHxSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.gbHxSub_diag` with the stated hypotheses. -/
lemma gbHxSub_diag : ∀ i : Fin 11, gbHxSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.gbHxSub_det` with the stated hypotheses. -/
lemma gbHxSub_det : gbHxSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular gbHxSub_block]
  simp [gbHxSub_diag]

/-- Source contract for `QecReproduction.gbHxSub_rank` with the stated hypotheses. -/
lemma gbHxSub_rank : gbHxSub.rank = 11 := by
  have hunit : IsUnit gbHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr gbHxSub_det
  calc
    gbHxSub.rank = Fintype.card (Fin 11) := Matrix.rank_of_isUnit _ hunit
    _ = 11 := by norm_num

/-- Source contract for `QecReproduction.gbHzSub_block` with the stated hypotheses. -/
lemma gbHzSub_block : gbHzSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.gbHzSub_diag` with the stated hypotheses. -/
lemma gbHzSub_diag : ∀ i : Fin 11, gbHzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.gbHzSub_det` with the stated hypotheses. -/
lemma gbHzSub_det : gbHzSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular gbHzSub_block]
  simp [gbHzSub_diag]

/-- Source contract for `QecReproduction.gbHzSub_rank` with the stated hypotheses. -/
lemma gbHzSub_rank : gbHzSub.rank = 11 := by
  have hunit : IsUnit gbHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr gbHzSub_det
  calc
    gbHzSub.rank = Fintype.card (Fin 11) := Matrix.rank_of_isUnit _ hunit
    _ = 11 := by norm_num

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.gb30Hx_rank_ge_eleven` with the stated hypotheses. -/
lemma gb30Hx_rank_ge_eleven : 11 ≤ gb30Hx.rank := by
  have hle : gbHxSub.rank ≤ gb30Hx.rank := by
    simpa [gbHxSub] using Matrix.rank_submatrix_le gb30Hx gbHxRows11 gbHxCols11
  rwa [gbHxSub_rank] at hle

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.gb30Hz_rank_ge_eleven` with the stated hypotheses. -/
lemma gb30Hz_rank_ge_eleven : 11 ≤ gb30Hz.rank := by
  have hle : gbHzSub.rank ≤ gb30Hz.rank := by
    simpa [gbHzSub] using Matrix.rank_submatrix_le gb30Hz gbHzRows11 gbHzCols11
  rwa [gbHzSub_rank] at hle

/-- Source contract for `QecReproduction.gb30Hx_rank` with the stated hypotheses. -/
lemma gb30Hx_rank : gb30Hx.rank = 11 :=
  le_antisymm gb30Hx_rank_le_eleven gb30Hx_rank_ge_eleven

/-- Source contract for `QecReproduction.gb30Hz_rank` with the stated hypotheses. -/
lemma gb30Hz_rank : gb30Hz.rank = 11 :=
  le_antisymm gb30Hz_rank_le_eleven gb30Hz_rank_ge_eleven

/-- Source contract for `QecReproduction.gb30_encodedQubits` with the stated hypotheses. -/
lemma gb30_encodedQubits : gb30.encodedQubits = 8 := by
  unfold CssData.encodedQubits
  change 30 - gb30Hx.rank - gb30Hz.rank = 8
  rw [gb30Hx_rank, gb30Hz_rank]

/-- The finite algebraic facts checked for gb30; distance is deliberately absent. -/
theorem gb30_algebraic_facts :
    gb30Hx * gb30Hzᵀ = 0 ∧ gb30Hx.rank = 11 ∧
      gb30Hz.rank = 11 ∧ gb30.encodedQubits = 8 :=
  ⟨gb30_compat, gb30Hx_rank, gb30Hz_rank, gb30_encodedQubits⟩

/-- The qpanda catalog distance value, now proved for this finite table. -/
def gb30DistanceClaim : Nat := 4


def gsupport {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.gbitWeight_eq_support_card` with the stated hypotheses. -/
lemma gbitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (gsupport v).card := rfl

/-- Source contract for `QecReproduction.gzmod_eq_zero_or_one` with the stated hypotheses. -/
lemma gzmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.glow_weight_cases` with the stated hypotheses. -/
lemma glow_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 3) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) ∨
      (∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) +
          Pi.single k (1 : ZMod 2)) := by
  classical
  have hcard : (gsupport z).card ≤ 3 := by simpa [gbitWeight_eq_support_card] using hw
  interval_cases h : (gsupport z).card
  · left
    have hsupp : gsupport z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ gsupport z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [gsupport, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ gsupport z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [gsupport] using hmem
      rcases gzmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ gsupport z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [gsupport, hne])
      simp [hji, h0]
  · right; right; left
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ gsupport z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [gsupport] using hmem
      rcases gzmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ gsupport z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [gsupport] using hmem
        rcases gzmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ gsupport z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [gsupport, hne])
        simp [hki, hkj, h0]
  · right; right; right
    rcases Finset.card_eq_three.mp h with ⟨i, j, k, hij, hik, hjk, hsupp⟩
    refine ⟨i, j, k, hij, hik, hjk, ?_⟩
    funext n
    by_cases hni : n = i
    · subst hni
      have hmem : n ∈ gsupport z := by simp [hsupp]
      have hne : z n ≠ 0 := by simpa [gsupport] using hmem
      rcases gzmod_eq_zero_or_one (z n) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij, hik]
    · by_cases hnj : n = j
      · subst hnj
        have hmem : n ∈ gsupport z := by simp [hsupp]
        have hne : z n ≠ 0 := by simpa [gsupport] using hmem
        rcases gzmod_eq_zero_or_one (z n) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hni, hjk]
      · by_cases hnk : n = k
        · subst hnk
          have hmem : n ∈ gsupport z := by simp [hsupp]
          have hne : z n ≠ 0 := by simpa [gsupport] using hmem
          rcases gzmod_eq_zero_or_one (z n) with h0 | h1
          · exact (hne h0).elim
          · simp [h1, hni, hnj]
        · have hnot : n ∉ gsupport z := by simp [hsupp, hni, hnj, hnk]
          have h0 : z n = 0 := by
            by_contra hne
            exact hnot (by simp [gsupport, hne])
          simp [hni, hnj, hnk, h0]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.zmod2_eq_of_add_eq_zero` with the stated hypotheses. -/
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' := add_eq_zero_iff_eq_neg.mp h
  simpa using h'

/-- Source contract for `QecReproduction.mulVec_single_fun` with the stated hypotheses. -/
lemma mulVec_single_fun {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι (ZMod 2)) (i : ι) :
    H *ᵥ Pi.single i (1 : ZMod 2) = fun r : κ => H r i := by
  rw [Matrix.mulVec_single]
  funext r
  simp [Matrix.col]

/-- Source contract for `QecReproduction.mulVec_pair_fun` with the stated hypotheses. -/
lemma mulVec_pair_fun {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι (ZMod 2)) (i j : ι) :
    H *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) =
      fun r : κ => H r i + H r j := by
  rw [Matrix.mulVec_add, mulVec_single_fun, mulVec_single_fun]
  rfl

/-- Source contract for `QecReproduction.mulVec_triple_fun` with the stated hypotheses. -/
lemma mulVec_triple_fun {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι (ZMod 2)) (i j k : ι) :
    H *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) +
      Pi.single k (1 : ZMod 2)) = fun r : κ => H r i + H r j + H r k := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, mulVec_single_fun, mulVec_single_fun,
    mulVec_single_fun]
  rfl

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.no_low_kernel_of_columns` with the stated hypotheses. -/
lemma no_low_kernel_of_columns {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι (ZMod 2))
    (hsum : ∀ j : ι, (∑ i : κ, H i j) = 1)
    (hdistinct : Function.Injective (fun j : ι => fun i : κ => H i j))
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 3) (hz : H *ᵥ z = 0) : z = 0 := by
  rcases glow_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hik, hjk, rfl⟩
  · rfl
  · have hcol : (fun r : κ => H r i) = 0 := by
      have hh := hz
      rw [mulVec_single_fun] at hh
      exact hh
    have h1 := hsum i
    rw [hcol] at h1
    simp at h1
  · have hcol : (fun r : κ => H r i + H r j) = 0 := by
      have hh := hz
      rw [mulVec_pair_fun] at hh
      exact hh
    have hEq : (fun r : κ => H r i) = (fun r : κ => H r j) := by
      funext r
      exact zmod2_eq_of_add_eq_zero (congrFun hcol r)
    exact (hij (hdistinct hEq)).elim
  · have hcol : (fun r : κ => H r i + H r j + H r k) = 0 := by
      have hh := hz
      rw [mulVec_triple_fun] at hh
      exact hh
    have h0 : (∑ r : κ, (H r i + H r j + H r k)) = 0 := by
      rw [hcol]
      simp
    have h1 : (∑ r : κ, (H r i + H r j + H r k)) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hsum i, hsum j, hsum k]
      decide
    rw [h1] at h0
    norm_num at h0

/-- Source contract for `QecReproduction.gb30Hx_colWeight` with the stated hypotheses. -/
lemma gb30Hx_colWeight (j : Fin 30) :
    bitWeight (fun i : Fin 15 => gb30Hx i j) = 3 := by
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gb30Hx_colSum` with the stated hypotheses. -/
lemma gb30Hx_colSum (j : Fin 30) :
    (∑ i : Fin 15, gb30Hx i j) = 1 := by
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gb30Hx_colDistinct` with the stated hypotheses. -/
lemma gb30Hx_colDistinct : Function.Injective (fun j : Fin 30 => fun i : Fin 15 => gb30Hx i j) := by
  decide

/-- Source contract for `QecReproduction.gb30Hz_colWeight` with the stated hypotheses. -/
lemma gb30Hz_colWeight (j : Fin 30) :
    bitWeight (fun i : Fin 15 => gb30Hz i j) = 3 := by
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gb30Hz_colSum` with the stated hypotheses. -/
lemma gb30Hz_colSum (j : Fin 30) :
    (∑ i : Fin 15, gb30Hz i j) = 1 := by
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.gb30Hz_colDistinct` with the stated hypotheses. -/
lemma gb30Hz_colDistinct : Function.Injective (fun j : Fin 30 => fun i : Fin 15 => gb30Hz i j) := by
  decide

/-- Source contract for `QecReproduction.gb30Hx_no_low_kernel` with the stated hypotheses. -/
lemma gb30Hx_no_low_kernel (z : Fin 30 → ZMod 2) (hw : bitWeight z ≤ 3)
    (hz : gb30Hx *ᵥ z = 0) : z = 0 :=
  no_low_kernel_of_columns gb30Hx gb30Hx_colSum gb30Hx_colDistinct z hw hz

/-- Source contract for `QecReproduction.gb30Hz_no_low_kernel` with the stated hypotheses. -/
lemma gb30Hz_no_low_kernel (x : Fin 30 → ZMod 2) (hw : bitWeight x ≤ 3)
    (hx : gb30Hz *ᵥ x = 0) : x = 0 :=
  no_low_kernel_of_columns gb30Hz gb30Hz_colSum gb30Hz_colDistinct x hw hx

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.cssDistance_ge_four_of_no_low_kernel` with the stated hypotheses. -/
lemma cssDistance_ge_four_of_no_low_kernel {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
    [Fintype κZ] (c : CssData ι κX κZ)
    (hZ : ∀ z : ι → ZMod 2, c.hX *ᵥ z = 0 → bitWeight z ≤ 3 → z = 0)
    (hX : ∀ x : ι → ZMod 2, c.hZ *ᵥ x = 0 → bitWeight x ≤ 3 → x = 0) :
    (4 : ℕ∞) ≤ cssDistance c := by
  unfold cssDistance
  apply le_min
  · apply le_sInf
    rintro w ⟨z, hz, hzout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight z < 4 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight z ≤ 3 := by omega
    have hzero := hZ z hz hle
    rw [hzero] at hzout
    exact hzout (by simp)
  · apply le_sInf
    rintro w ⟨x, hx, hxout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight x < 4 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight x ≤ 3 := by omega
    have hzero := hX x hx hle
    rw [hzero] at hxout
    exact hxout (by simp)

/-- Source contract for `QecReproduction.not_mem_range_of_separator_gb` with the stated hypotheses. -/
lemma not_mem_range_of_separator_gb {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι (ZMod 2)) (x l : ι → ZMod 2)
    (hHl : H *ᵥ l = 0) (hxl : x ⬝ᵥ l = 1) :
    x ∉ LinearMap.range (Matrix.mulVecLin Hᵀ) := by
  intro hx
  rcases hx with ⟨a, ha⟩
  have hxa0 : x = Matrix.vecMul a H := by simpa [Matrix.mulVecLin_apply] using ha.symm
  have hxa1 : Matrix.vecMul a H = Hᵀ *ᵥ a := by
    simpa using Matrix.vecMul_transpose Hᵀ a
  have hxa : x = Hᵀ *ᵥ a := hxa0.trans hxa1
  rw [hxa] at hxl
  have hcomm : (Hᵀ *ᵥ a) ⬝ᵥ l = l ⬝ᵥ (Hᵀ *ᵥ a) := by
    simp [dotProduct, mul_comm]
  rw [hcomm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hHl, zero_dotProduct] at hxl
  norm_num at hxl

def gb30XWitness : Fin 30 → ZMod 2 := grow ({2, 13, 14, 15} : Finset (Fin 30))
def gb30ZWitness : Fin 30 → ZMod 2 := grow ({6, 12, 14, 16} : Finset (Fin 30))

/-- Source contract for `QecReproduction.gb30XWitness_Hz` with the stated hypotheses. -/
lemma gb30XWitness_Hz : gb30Hz *ᵥ gb30XWitness = 0 := by
  decide

/-- Source contract for `QecReproduction.gb30ZWitness_Hx` with the stated hypotheses. -/
lemma gb30ZWitness_Hx : gb30Hx *ᵥ gb30ZWitness = 0 := by
  decide

/-- Source contract for `QecReproduction.gb30_witness_dot` with the stated hypotheses. -/
lemma gb30_witness_dot : gb30XWitness ⬝ᵥ gb30ZWitness = 1 := by
  decide

/-- Source contract for `QecReproduction.gb30XWitness_not_mem` with the stated hypotheses. -/
lemma gb30XWitness_not_mem :
    gb30XWitness ∉ LinearMap.range (Matrix.mulVecLin gb30Hxᵀ) :=
  not_mem_range_of_separator_gb gb30Hx gb30XWitness gb30ZWitness
    gb30ZWitness_Hx gb30_witness_dot

/-- Source contract for `QecReproduction.gb30XWitness_weight` with the stated hypotheses. -/
lemma gb30XWitness_weight : bitWeight gb30XWitness = 4 := by
  decide

/-- Source contract for `QecReproduction.gb30_cssDistance_le_four` with the stated hypotheses. -/
lemma gb30_cssDistance_le_four : cssDistance gb30 ≤ (4 : ℕ∞) := by
  rw [cssDistance_eq_logical]
  apply sInf_le
  refine ⟨gb30XWitness, 0, by simp, gb30XWitness_Hz, ?_, ?_⟩
  · intro h
    exact gb30XWitness_not_mem h.1
  · have hw : pauliWeight gb30XWitness 0 = 4 := by
      simpa [pauliWeight, bitWeight] using gb30XWitness_weight
    exact_mod_cast hw

/-- Source contract for `QecReproduction.gb30_cssDistance_ge_four` with the stated hypotheses. -/
lemma gb30_cssDistance_ge_four : (4 : ℕ∞) ≤ cssDistance gb30 := by
  apply cssDistance_ge_four_of_no_low_kernel gb30
  · intro z hz hw
    exact gb30Hx_no_low_kernel z hw (by simpa [gb30] using hz)
  · intro x hx hw
    exact gb30Hz_no_low_kernel x hw (by simpa [gb30] using hx)

/-- Source contract for `QecReproduction.gb30_cssDistance_eq_four` with the stated hypotheses. -/
theorem gb30_cssDistance_eq_four : cssDistance gb30 = 4 :=
  le_antisymm gb30_cssDistance_le_four gb30_cssDistance_ge_four


end QecReproduction
