module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Bivariate-bicycle code `[[18,2,3]]` as a Frozen `CssData`

This file connects the qpanda `make_bb3x3()` table to the Frozen CSS
interface.  It proves CSS compatibility, explicit row ranks `8/8`, `k = 2`,
`cssDistance = 3` by excluding logical operators of weight at most two, and
the finite decoder theorem `CorrectsUpTo 1`.

The distance evidence in the certificate is qpanda's `Computation`
(`bounded exhaustive search over N(S)\S up to weight 3`).  The Lean proof is
independent: the weight-3 logical witness gives `d <= 3`, and the exhaustive
low-weight stabilizer reduction gives `d >= 3`.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def bhx0 : Finset (Fin 18) := {0, 1, 9, 12}
def bhx1 : Finset (Fin 18) := {1, 2, 10, 13}
def bhx2 : Finset (Fin 18) := {0, 2, 11, 14}
def bhx3 : Finset (Fin 18) := {3, 4, 12, 15}
def bhx4 : Finset (Fin 18) := {4, 5, 13, 16}
def bhx5 : Finset (Fin 18) := {3, 5, 14, 17}
def bhx6 : Finset (Fin 18) := {6, 7, 9, 15}
def bhx7 : Finset (Fin 18) := {7, 8, 10, 16}
def bhx8 : Finset (Fin 18) := {6, 8, 11, 17}

def bhz0 : Finset (Fin 18) := {0, 6, 9, 11}
def bhz1 : Finset (Fin 18) := {1, 7, 9, 10}
def bhz2 : Finset (Fin 18) := {2, 8, 10, 11}
def bhz3 : Finset (Fin 18) := {0, 3, 12, 14}
def bhz4 : Finset (Fin 18) := {1, 4, 12, 13}
def bhz5 : Finset (Fin 18) := {2, 5, 13, 14}
def bhz6 : Finset (Fin 18) := {3, 6, 15, 17}
def bhz7 : Finset (Fin 18) := {4, 7, 15, 16}
def bhz8 : Finset (Fin 18) := {5, 8, 16, 17}

def brow (s : Finset (Fin 18)) : Fin 18 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def bb3Hx : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  ![brow bhx0, brow bhx1, brow bhx2, brow bhx3, brow bhx4,
    brow bhx5, brow bhx6, brow bhx7, brow bhx8]

def bb3Hz : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  ![brow bhz0, brow bhz1, brow bhz2, brow bhz3, brow bhz4,
    brow bhz5, brow bhz6, brow bhz7, brow bhz8]

/-- Source contract for `QecReproduction.bb3_compat` with the stated hypotheses. -/
theorem bb3_compat : bb3Hx * bb3Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def bb3 : CssData (Fin 18) (Fin 9) (Fin 9) where
  hX := bb3Hx
  hZ := bb3Hz
  hcompat := bb3_compat

example : bb3.numQubits = 18 := rfl

/-! ## Row rank 8

Both check matrices have the single relation "sum of all nine rows is zero".
The upper bound follows from that relation; the lower bound is an explicit
invertible 8-by-8 minor.
-/

/-- Source contract for `QecReproduction.bb3Hx_row_sum` with the stated hypotheses. -/
lemma bb3Hx_row_sum : (∑ i : Fin 9, bb3Hx.row i) = 0 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.bb3Hz_row_sum` with the stated hypotheses. -/
lemma bb3Hz_row_sum : (∑ i : Fin 9, bb3Hz.row i) = 0 := by
  funext j
  fin_cases j <;> decide

def bbHx8 : Fin 8 → (Fin 18 → ZMod 2) := fun i => bb3Hx.row i.castSucc
def bbHz8 : Fin 8 → (Fin 18 → ZMod 2) := fun i => bb3Hz.row i.castSucc

abbrev bbHx8set : Set (Fin 18 → ZMod 2) := Set.range bbHx8
abbrev bbHz8set : Set (Fin 18 → ZMod 2) := Set.range bbHz8

/-- Source contract for `QecReproduction.bbHx_row_last_mem_span` with the stated hypotheses. -/
lemma bbHx_row_last_mem_span :
    bb3Hx.row (Fin.last 8) ∈ Submodule.span (ZMod 2) bbHx8set := by
  have hsum := bb3Hx_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : bb3Hx.row (Fin.last 8) = ∑ i : Fin 8, bb3Hx.row i.castSucc := by
    have hna : -(∑ i : Fin 8, bb3Hx.row i.castSucc) = bb3Hx.row (Fin.last 8) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 8, bb3Hx.row i.castSucc) =
        ∑ i : Fin 8, bb3Hx.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 8, bb3Hx.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.bbHz_row_last_mem_span` with the stated hypotheses. -/
lemma bbHz_row_last_mem_span :
    bb3Hz.row (Fin.last 8) ∈ Submodule.span (ZMod 2) bbHz8set := by
  have hsum := bb3Hz_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : bb3Hz.row (Fin.last 8) = ∑ i : Fin 8, bb3Hz.row i.castSucc := by
    have hna : -(∑ i : Fin 8, bb3Hz.row i.castSucc) = bb3Hz.row (Fin.last 8) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 8, bb3Hz.row i.castSucc) =
        ∑ i : Fin 8, bb3Hz.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 8, bb3Hz.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.bb3Hx_span_eq` with the stated hypotheses. -/
lemma bb3Hx_span_eq : Submodule.span (ZMod 2) (Set.range bb3Hx.row) =
    Submodule.span (ZMod 2) bbHx8set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact bbHx_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.bb3Hz_span_eq` with the stated hypotheses. -/
lemma bb3Hz_span_eq : Submodule.span (ZMod 2) (Set.range bb3Hz.row) =
    Submodule.span (ZMod 2) bbHz8set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact bbHz_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.bb3Hx_rank_le_eight` with the stated hypotheses. -/
lemma bb3Hx_rank_le_eight : bb3Hx.rank ≤ 8 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [bb3Hx_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) bbHx8set) ≤
        (bbHx8set).toFinset.card := finrank_span_le_card _
    _ ≤ 8 := by
      simpa [bbHx8set] using (Finset.card_image_le (s := Finset.univ) (f := bbHx8))

/-- Source contract for `QecReproduction.bb3Hz_rank_le_eight` with the stated hypotheses. -/
lemma bb3Hz_rank_le_eight : bb3Hz.rank ≤ 8 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [bb3Hz_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) bbHz8set) ≤
        (bbHz8set).toFinset.card := finrank_span_le_card _
    _ ≤ 8 := by
      simpa [bbHz8set] using (Finset.card_image_le (s := Finset.univ) (f := bbHz8))

def bbHxRows8 : Fin 8 → Fin 9
  | 0 => 6 | 1 => 7 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 5 | 7 => 4

def bbHxCols8 : Fin 8 → Fin 18
  | 0 => 6 | 1 => 7 | 2 => 9 | 3 => 0 | 4 => 1 | 5 => 12 | 6 => 3 | 7 => 4

def bbHzRows8 : Fin 8 → Fin 9
  | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 7 | 5 => 0 | 6 => 3 | 7 => 6

def bbHzCols8 : Fin 8 → Fin 18
  | 0 => 5 | 1 => 2 | 2 => 10 | 3 => 1 | 4 => 4 | 5 => 9 | 6 => 0 | 7 => 3

def bbHxSub : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  bb3Hx.submatrix bbHxRows8 bbHxCols8

def bbHzSub : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  bb3Hz.submatrix bbHzRows8 bbHzCols8

/-- Source contract for `QecReproduction.bbHxSub_block` with the stated hypotheses. -/
lemma bbHxSub_block : bbHxSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.bbHxSub_diag` with the stated hypotheses. -/
lemma bbHxSub_diag : ∀ i : Fin 8, bbHxSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.bbHxSub_det` with the stated hypotheses. -/
lemma bbHxSub_det : bbHxSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular bbHxSub_block]
  simp [bbHxSub_diag]

/-- Source contract for `QecReproduction.bbHxSub_rank` with the stated hypotheses. -/
lemma bbHxSub_rank : bbHxSub.rank = 8 := by
  have hunit : IsUnit bbHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr bbHxSub_det
  calc
    bbHxSub.rank = Fintype.card (Fin 8) := Matrix.rank_of_isUnit _ hunit
    _ = 8 := by norm_num

/-- Source contract for `QecReproduction.bbHzSub_block` with the stated hypotheses. -/
lemma bbHzSub_block : bbHzSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.bbHzSub_diag` with the stated hypotheses. -/
lemma bbHzSub_diag : ∀ i : Fin 8, bbHzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.bbHzSub_det` with the stated hypotheses. -/
lemma bbHzSub_det : bbHzSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular bbHzSub_block]
  simp [bbHzSub_diag]

/-- Source contract for `QecReproduction.bbHzSub_rank` with the stated hypotheses. -/
lemma bbHzSub_rank : bbHzSub.rank = 8 := by
  have hunit : IsUnit bbHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr bbHzSub_det
  calc
    bbHzSub.rank = Fintype.card (Fin 8) := Matrix.rank_of_isUnit _ hunit
    _ = 8 := by norm_num

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.bb3Hx_rank_ge_eight` with the stated hypotheses. -/
lemma bb3Hx_rank_ge_eight : 8 ≤ bb3Hx.rank := by
  have hle : bbHxSub.rank ≤ bb3Hx.rank := by
    simpa [bbHxSub] using Matrix.rank_submatrix_le bb3Hx bbHxRows8 bbHxCols8
  rwa [bbHxSub_rank] at hle

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.bb3Hz_rank_ge_eight` with the stated hypotheses. -/
lemma bb3Hz_rank_ge_eight : 8 ≤ bb3Hz.rank := by
  have hle : bbHzSub.rank ≤ bb3Hz.rank := by
    simpa [bbHzSub] using Matrix.rank_submatrix_le bb3Hz bbHzRows8 bbHzCols8
  rwa [bbHzSub_rank] at hle

/-- Source contract for `QecReproduction.bb3Hx_rank` with the stated hypotheses. -/
lemma bb3Hx_rank : bb3Hx.rank = 8 :=
  le_antisymm bb3Hx_rank_le_eight bb3Hx_rank_ge_eight

/-- Source contract for `QecReproduction.bb3Hz_rank` with the stated hypotheses. -/
lemma bb3Hz_rank : bb3Hz.rank = 8 :=
  le_antisymm bb3Hz_rank_le_eight bb3Hz_rank_ge_eight

/-- Source contract for `QecReproduction.bb3_encodedQubits` with the stated hypotheses. -/
lemma bb3_encodedQubits : bb3.encodedQubits = 2 := by
  unfold CssData.encodedQubits
  change 18 - bb3Hx.rank - bb3Hz.rank = 2
  rw [bb3Hx_rank, bb3Hz_rank]

/-! ## Distance 3

A weight-3 logical X witness has weight 3; every Pauli of weight at most 2
that commutes with the opposite check matrix is in the corresponding
stabilizer span.  This is the finite form of the certificate's
"no logical below weight 3" claim.
-/

def cssBB3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssBB3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssBB3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssBB3_support v).card := rfl

/-- Source contract for `QecReproduction.cssBB3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssBB3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssBB3_low_weight_cases` with the stated hypotheses. -/
lemma cssBB3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssBB3_support z).card ≤ 2 := by simpa [cssBB3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssBB3_support z).card
  · left
    have hsupp : cssBB3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssBB3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssBB3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssBB3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssBB3_support] using hmem
      rcases cssBB3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssBB3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssBB3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssBB3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssBB3_support] using hmem
      rcases cssBB3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssBB3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssBB3_support] using hmem
        rcases cssBB3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssBB3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssBB3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssBB3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssBB3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssBB3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssBB3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
    [Fintype κZ] (c : CssData ι κX κZ)
    (hZ : ∀ z : ι → ZMod 2, c.hX *ᵥ z = 0 → bitWeight z ≤ 2 →
      z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ))
    (hX : ∀ x : ι → ZMod 2, c.hZ *ᵥ x = 0 → bitWeight x ≤ 2 →
      x ∈ LinearMap.range (Matrix.mulVecLin c.hXᵀ)) :
    3 ≤ cssDistance c := by
  unfold cssDistance
  apply le_min
  · apply le_sInf
    rintro w ⟨z, hz, hzout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight z < 3 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight z ≤ 2 := by omega
    exact hzout (hZ z hz hle)
  · apply le_sInf
    rintro w ⟨x, hx, hxout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight x < 3 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight x ≤ 2 := by omega
    exact hxout (hX x hx hle)

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.bb3_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma bb3_Hz_stab_of_low_weight (z : Fin 18 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : bb3Hx *ᵥ z = 0) :
    ∃ a : Fin 9 → ZMod 2, bb3Hzᵀ *ᵥ a = z := by
  rcases cssBB3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 18,
      bb3Hx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, bb3Hzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 18, i ≠ j →
      bb3Hx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, bb3Hzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.bb3_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma bb3_Hx_stab_of_low_weight (x : Fin 18 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : bb3Hz *ᵥ x = 0) :
    ∃ a : Fin 9 → ZMod 2, bb3Hxᵀ *ᵥ a = x := by
  rcases cssBB3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 18,
      bb3Hz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, bb3Hxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 18, i ≠ j →
      bb3Hz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, bb3Hxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def bbXLogical : Fin 18 → ZMod 2 := brow ({0, 3, 6} : Finset (Fin 18))
def bbZLogical : Fin 18 → ZMod 2 := brow ({0, 1, 2} : Finset (Fin 18))

/-- Source contract for `QecReproduction.bbXLogical_Hz` with the stated hypotheses. -/
lemma bbXLogical_Hz : bb3Hz *ᵥ bbXLogical = 0 := by decide
/-- Source contract for `QecReproduction.bbZLogical_Hx` with the stated hypotheses. -/
lemma bbZLogical_Hx : bb3Hx *ᵥ bbZLogical = 0 := by decide
/-- Source contract for `QecReproduction.bbXLogical_not_mem` with the stated hypotheses. -/
lemma bbXLogical_not_mem :
    bbXLogical ∉ LinearMap.range (Matrix.mulVecLin bb3Hxᵀ) :=
  cssBB3_not_mem_range_of_separator bb3Hx bbXLogical bbZLogical bbZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.bb3_cssDistance_eq_three` with the stated hypotheses. -/
lemma bb3_cssDistance_eq_three : cssDistance bb3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨bbXLogical, 0, by simp, bbXLogical_Hz, ?_, ?_⟩
    · intro h
      exact bbXLogical_not_mem h.1
    · decide
  · exact cssBB3_cssDistance_ge_three_of_low_weight bb3
      (fun z hz hw => by
        rcases bb3_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* bb3Hz = bb3Hzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose bb3Hzᵀ a
        simpa [Matrix.mulVecLin_apply, bb3] using hvec.trans ha)
      (fun x hx hw => by
        rcases bb3_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* bb3Hx = bb3Hxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose bb3Hxᵀ a
        simpa [Matrix.mulVecLin_apply, bb3] using hvec.trans ha)

/-- Source contract for `QecReproduction.bb3_correctsUpTo_one` with the stated hypotheses. -/
theorem bb3_correctsUpTo_one : CorrectsUpTo (clause1Prog bb3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [bb3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.bb3_minimumWeightSound` with the stated hypotheses. -/
theorem bb3_minimumWeightSound : MinimumWeightSound (clause1Prog bb3) :=
  clause1Prog_minimumWeightSound bb3

end QecReproduction
