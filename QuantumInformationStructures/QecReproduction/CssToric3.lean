module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Toric code `[[18,2,3]]` as a Frozen `CssData`

Generated from the qpanda certificate table.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def cssToric3_tx0 : Finset (Fin 18) := {0, 2, 9, 15}
def cssToric3_tx1 : Finset (Fin 18) := {1, 0, 10, 16}
def cssToric3_tx2 : Finset (Fin 18) := {2, 1, 11, 17}
def cssToric3_tx3 : Finset (Fin 18) := {3, 5, 12, 9}
def cssToric3_tx4 : Finset (Fin 18) := {4, 3, 13, 10}
def cssToric3_tx5 : Finset (Fin 18) := {5, 4, 14, 11}
def cssToric3_tx6 : Finset (Fin 18) := {6, 8, 15, 12}
def cssToric3_tx7 : Finset (Fin 18) := {7, 6, 16, 13}
def cssToric3_tx8 : Finset (Fin 18) := {8, 7, 17, 14}

def cssToric3_tz0 : Finset (Fin 18) := {0, 3, 9, 10}
def cssToric3_tz1 : Finset (Fin 18) := {1, 4, 10, 11}
def cssToric3_tz2 : Finset (Fin 18) := {2, 5, 11, 9}
def cssToric3_tz3 : Finset (Fin 18) := {3, 6, 12, 13}
def cssToric3_tz4 : Finset (Fin 18) := {4, 7, 13, 14}
def cssToric3_tz5 : Finset (Fin 18) := {5, 8, 14, 12}
def cssToric3_tz6 : Finset (Fin 18) := {6, 0, 15, 16}
def cssToric3_tz7 : Finset (Fin 18) := {7, 1, 16, 17}
def cssToric3_tz8 : Finset (Fin 18) := {8, 2, 17, 15}

def row18 (s : Finset (Fin 18)) : Fin 18 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def toric3Hx : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  ![row18 cssToric3_tx0, row18 cssToric3_tx1, row18 cssToric3_tx2, row18 cssToric3_tx3, row18 cssToric3_tx4, row18 cssToric3_tx5, row18 cssToric3_tx6, row18 cssToric3_tx7, row18 cssToric3_tx8]

def toric3Hz : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  ![row18 cssToric3_tz0, row18 cssToric3_tz1, row18 cssToric3_tz2, row18 cssToric3_tz3, row18 cssToric3_tz4, row18 cssToric3_tz5, row18 cssToric3_tz6, row18 cssToric3_tz7, row18 cssToric3_tz8]

/-- Source contract for `QecReproduction.toric3_compat` with the stated hypotheses. -/
theorem toric3_compat : toric3Hx * toric3Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def toric3 : CssData (Fin 18) (Fin 9) (Fin 9) where
  hX := toric3Hx
  hZ := toric3Hz
  hcompat := toric3_compat

example : toric3.numQubits = 18 := rfl

def cssToric3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssToric3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssToric3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssToric3_support v).card := rfl

/-- Source contract for `QecReproduction.cssToric3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssToric3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssToric3_low_weight_cases` with the stated hypotheses. -/
lemma cssToric3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssToric3_support z).card ≤ 2 := by simpa [cssToric3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssToric3_support z).card
  · left
    have hsupp : cssToric3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssToric3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssToric3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssToric3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssToric3_support] using hmem
      rcases cssToric3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssToric3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssToric3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssToric3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssToric3_support] using hmem
      rcases cssToric3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssToric3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssToric3_support] using hmem
        rcases cssToric3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssToric3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssToric3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssToric3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssToric3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssToric3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssToric3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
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
/-- Source contract for `QecReproduction.toric3_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma toric3_Hz_stab_of_low_weight (z : Fin 18 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : toric3Hx *ᵥ z = 0) :
    ∃ a : Fin 9 → ZMod 2, toric3Hzᵀ *ᵥ a = z := by
  rcases cssToric3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 18,
      toric3Hx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, toric3Hzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 18, i ≠ j →
      toric3Hx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, toric3Hzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.toric3_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma toric3_Hx_stab_of_low_weight (x : Fin 18 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : toric3Hz *ᵥ x = 0) :
    ∃ a : Fin 9 → ZMod 2, toric3Hxᵀ *ᵥ a = x := by
  rcases cssToric3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 18,
      toric3Hz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, toric3Hxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 18, i ≠ j →
      toric3Hz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 9 → ZMod 2, toric3Hxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def toricXLogical : Fin 18 → ZMod 2 := row18 ({0, 3, 6} : Finset (Fin 18))
def toricZLogical : Fin 18 → ZMod 2 := row18 ({0, 1, 2} : Finset (Fin 18))

/-- Source contract for `QecReproduction.toricXLogical_Hz` with the stated hypotheses. -/
lemma toricXLogical_Hz : toric3Hz *ᵥ toricXLogical = 0 := by decide
/-- Source contract for `QecReproduction.toricZLogical_Hx` with the stated hypotheses. -/
lemma toricZLogical_Hx : toric3Hx *ᵥ toricZLogical = 0 := by decide
/-- Source contract for `QecReproduction.toricXLogical_not_mem` with the stated hypotheses. -/
lemma toricXLogical_not_mem : toricXLogical ∉ LinearMap.range (Matrix.mulVecLin toric3Hxᵀ) :=
  cssToric3_not_mem_range_of_separator toric3Hx toricXLogical toricZLogical toricZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.toric3_cssDistance_eq_three` with the stated hypotheses. -/
lemma toric3_cssDistance_eq_three : cssDistance toric3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨toricXLogical, 0, by simp, toricXLogical_Hz, ?_, ?_⟩
    · intro h
      exact toricXLogical_not_mem h.1
    · decide
  · exact cssToric3_cssDistance_ge_three_of_low_weight toric3
      (fun z hz hw => by
        rcases toric3_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* toric3Hz = toric3Hzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose toric3Hzᵀ a
        simpa [Matrix.mulVecLin_apply, toric3] using hvec.trans ha)
      (fun x hx hw => by
        rcases toric3_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* toric3Hx = toric3Hxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose toric3Hxᵀ a
        simpa [Matrix.mulVecLin_apply, toric3] using hvec.trans ha)


/-- Source contract for `QecReproduction.toric3Hx_row_sum` with the stated hypotheses. -/
lemma toric3Hx_row_sum : (∑ i : Fin 9, toric3Hx.row i) = 0 := by
  funext j
  fin_cases j <;> decide

/-- Source contract for `QecReproduction.toric3Hz_row_sum` with the stated hypotheses. -/
lemma toric3Hz_row_sum : (∑ i : Fin 9, toric3Hz.row i) = 0 := by
  funext j
  fin_cases j <;> decide

def toricHx8 : Fin 8 → (Fin 18 → ZMod 2) := fun i => toric3Hx.row i.castSucc
def toricHz8 : Fin 8 → (Fin 18 → ZMod 2) := fun i => toric3Hz.row i.castSucc

abbrev toricHx8set : Set (Fin 18 → ZMod 2) := Set.range toricHx8
abbrev toricHz8set : Set (Fin 18 → ZMod 2) := Set.range toricHz8

/-- Source contract for `QecReproduction.toricHx_row_last_mem_span` with the stated hypotheses. -/
lemma toricHx_row_last_mem_span :
    toric3Hx.row (Fin.last 8) ∈ Submodule.span (ZMod 2) toricHx8set := by
  have hsum := toric3Hx_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric3Hx.row (Fin.last 8) = ∑ i : Fin 8, toric3Hx.row i.castSucc := by
    have hna : -(∑ i : Fin 8, toric3Hx.row i.castSucc) = toric3Hx.row (Fin.last 8) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 8, toric3Hx.row i.castSucc) =
        ∑ i : Fin 8, toric3Hx.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 8, toric3Hx.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toricHz_row_last_mem_span` with the stated hypotheses. -/
lemma toricHz_row_last_mem_span :
    toric3Hz.row (Fin.last 8) ∈ Submodule.span (ZMod 2) toricHz8set := by
  have hsum := toric3Hz_row_sum
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : toric3Hz.row (Fin.last 8) = ∑ i : Fin 8, toric3Hz.row i.castSucc := by
    have hna : -(∑ i : Fin 8, toric3Hz.row i.castSucc) = toric3Hz.row (Fin.last 8) :=
      neg_eq_of_add_eq_zero_right hsum
    have hneg : -(∑ i : Fin 8, toric3Hz.row i.castSucc) =
        ∑ i : Fin 8, toric3Hz.row i.castSucc := by
      funext j
      exact (by decide : ∀ a : ZMod 2, -a = a) ((∑ i : Fin 8, toric3Hz.row i.castSucc) j)
    exact (hneg.symm.trans hna).symm
  rw [hlast]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

/-- Source contract for `QecReproduction.toric3Hx_span_eq` with the stated hypotheses. -/
lemma toric3Hx_span_eq : Submodule.span (ZMod 2) (Set.range toric3Hx.row) =
    Submodule.span (ZMod 2) toricHx8set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toricHx_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric3Hz_span_eq` with the stated hypotheses. -/
lemma toric3Hz_span_eq : Submodule.span (ZMod 2) (Set.range toric3Hz.row) =
    Submodule.span (ZMod 2) toricHz8set := by
  apply Submodule.span_eq_span
  · rintro v ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact toricHz_row_last_mem_span
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, rfl⟩

/-- Source contract for `QecReproduction.toric3Hx_rank_le_eight` with the stated hypotheses. -/
lemma toric3Hx_rank_le_eight : toric3Hx.rank ≤ 8 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric3Hx_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toricHx8set) ≤
        (toricHx8set).toFinset.card := finrank_span_le_card _
    _ ≤ 8 := by
      simpa [toricHx8set] using (Finset.card_image_le (s := Finset.univ) (f := toricHx8))

/-- Source contract for `QecReproduction.toric3Hz_rank_le_eight` with the stated hypotheses. -/
lemma toric3Hz_rank_le_eight : toric3Hz.rank ≤ 8 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [toric3Hz_span_eq]
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) toricHz8set) ≤
        (toricHz8set).toFinset.card := finrank_span_le_card _
    _ ≤ 8 := by
      simpa [toricHz8set] using (Finset.card_image_le (s := Finset.univ) (f := toricHz8))

def hxRows8 : Fin 8 → Fin 9
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8

def hxCols8 : Fin 8 → Fin 18
  | 0 => 0 | 1 => 1 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12 | 6 => 13 | 7 => 14

def toricHxSub : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  toric3Hx.submatrix hxRows8 hxCols8

/-- Source contract for `QecReproduction.toricHxSub_block` with the stated hypotheses. -/
lemma toricHxSub_block : toricHxSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.toricHxSub_diag` with the stated hypotheses. -/
lemma toricHxSub_diag : ∀ i : Fin 8, toricHxSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.toricHxSub_det` with the stated hypotheses. -/
lemma toricHxSub_det : toricHxSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular toricHxSub_block]
  simp [toricHxSub_diag]

/-- Source contract for `QecReproduction.toricHxSub_rank` with the stated hypotheses. -/
lemma toricHxSub_rank : toricHxSub.rank = 8 := by
  have hunit : IsUnit toricHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr toricHxSub_det
  calc
    toricHxSub.rank = Fintype.card (Fin 8) := Matrix.rank_of_isUnit _ hunit
    _ = 8 := by norm_num

/-- Source contract for `QecReproduction.toric3Hx_rank_ge_eight` with the stated hypotheses. -/
lemma toric3Hx_rank_ge_eight : 8 ≤ toric3Hx.rank := by
  have hle : toricHxSub.rank ≤ toric3Hx.rank := by
    simpa [toricHxSub] using Matrix.rank_submatrix_le toric3Hx hxRows8 hxCols8
  rwa [toricHxSub_rank] at hle

/-- Source contract for `QecReproduction.toric3Hx_rank` with the stated hypotheses. -/
lemma toric3Hx_rank : toric3Hx.rank = 8 :=
  le_antisymm toric3Hx_rank_le_eight toric3Hx_rank_ge_eight

def hzRows8 : Fin 8 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7

def hzCols8 : Fin 8 → Fin 18
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 15 | 7 => 17

def toricHzSub : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  toric3Hz.submatrix hzRows8 hzCols8

/-- Source contract for `QecReproduction.toricHzSub_block` with the stated hypotheses. -/
lemma toricHzSub_block : toricHzSub.BlockTriangular (OrderDual.toDual) := by
  intro i j hij
  have hji : i < j := hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.toricHzSub_diag` with the stated hypotheses. -/
lemma toricHzSub_diag : ∀ i : Fin 8, toricHzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.toricHzSub_det` with the stated hypotheses. -/
lemma toricHzSub_det : toricHzSub.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular toricHzSub toricHzSub_block]
  simp [toricHzSub_diag]

/-- Source contract for `QecReproduction.toricHzSub_rank` with the stated hypotheses. -/
lemma toricHzSub_rank : toricHzSub.rank = 8 := by
  have hunit : IsUnit toricHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr toricHzSub_det
  calc
    toricHzSub.rank = Fintype.card (Fin 8) := Matrix.rank_of_isUnit _ hunit
    _ = 8 := by norm_num

/-- Source contract for `QecReproduction.toric3Hz_rank_ge_eight` with the stated hypotheses. -/
lemma toric3Hz_rank_ge_eight : 8 ≤ toric3Hz.rank := by
  have hle : toricHzSub.rank ≤ toric3Hz.rank := by
    simpa [toricHzSub] using Matrix.rank_submatrix_le toric3Hz hzRows8 hzCols8
  rwa [toricHzSub_rank] at hle

/-- Source contract for `QecReproduction.toric3Hz_rank` with the stated hypotheses. -/
lemma toric3Hz_rank : toric3Hz.rank = 8 :=
  le_antisymm toric3Hz_rank_le_eight toric3Hz_rank_ge_eight

/-- Source contract for `QecReproduction.toric3_encodedQubits` with the stated hypotheses. -/
lemma toric3_encodedQubits : toric3.encodedQubits = 2 := by
  unfold CssData.encodedQubits
  change 18 - toric3Hx.rank - toric3Hz.rank = 2
  rw [toric3Hx_rank, toric3Hz_rank]

/-- Source contract for `QecReproduction.toric3_correctsUpTo_one` with the stated hypotheses. -/
theorem toric3_correctsUpTo_one : CorrectsUpTo (clause1Prog toric3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [toric3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.toric3_minimumWeightSound` with the stated hypotheses. -/
theorem toric3_minimumWeightSound : MinimumWeightSound (clause1Prog toric3) :=
  clause1Prog_minimumWeightSound toric3

end QecReproduction
