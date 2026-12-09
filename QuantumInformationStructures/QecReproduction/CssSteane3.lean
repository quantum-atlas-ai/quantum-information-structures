module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Steane `[[7,1,3]]` as a Frozen `CssData`

This file constructs the self-dual Steane CSS table and proves compatibility,
rank 3/3, `k=1`, finite distance `d=3`, and the finite decoder facts.  The
logical witness is the weight-3 representative on qubits 0,1,6; no general
family proof is claimed.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open scoped ENNReal

namespace QecReproduction

def stx0 : Finset (Fin 7) := {0, 1, 2, 3}
def stx1 : Finset (Fin 7) := {0, 1, 4, 5}
def stx2 : Finset (Fin 7) := {0, 2, 4, 6}

def stz0 : Finset (Fin 7) := {0, 1, 2, 3}
def stz1 : Finset (Fin 7) := {0, 1, 4, 5}
def stz2 : Finset (Fin 7) := {0, 2, 4, 6}

def steanerow (s : Finset (Fin 7)) : Fin 7 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def steaneHx : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![steanerow stx0, steanerow stx1, steanerow stx2]

def steaneHz : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![steanerow stz0, steanerow stz1, steanerow stz2]

/-- Source contract for `QecReproduction.steane_compat` with the stated hypotheses. -/
theorem steane_compat : steaneHx * steaneHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def steaneHxCols : Fin 3 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2

def steaneHzCols : Fin 3 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2

def steaneHxSub : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  steaneHx.submatrix id steaneHxCols

def steaneHzSub : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  steaneHz.submatrix id steaneHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.steaneHxSub_det` with the stated hypotheses. -/
lemma steaneHxSub_det : steaneHxSub.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.steaneHzSub_det` with the stated hypotheses. -/
lemma steaneHzSub_det : steaneHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.steaneHxSub_rank` with the stated hypotheses. -/
lemma steaneHxSub_rank : steaneHxSub.rank = 3 := by
  have hunit : IsUnit steaneHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr steaneHxSub_det
  calc
    steaneHxSub.rank = Fintype.card (Fin 3) := Matrix.rank_of_isUnit _ hunit
    _ = 3 := by norm_num

/-- Source contract for `QecReproduction.steaneHx_rank` with the stated hypotheses. -/
lemma steaneHx_rank : steaneHx.rank = 3 := by
  apply le_antisymm
  · exact Matrix.rank_le_height steaneHx
  · have hle : steaneHxSub.rank ≤ steaneHx.rank := by
      simpa [steaneHxSub] using Matrix.rank_submatrix_le steaneHx id steaneHxCols
    rwa [steaneHxSub_rank] at hle

/-- Source contract for `QecReproduction.steaneHzSub_rank` with the stated hypotheses. -/
lemma steaneHzSub_rank : steaneHzSub.rank = 3 := by
  have hunit : IsUnit steaneHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr steaneHzSub_det
  calc
    steaneHzSub.rank = Fintype.card (Fin 3) := Matrix.rank_of_isUnit _ hunit
    _ = 3 := by norm_num

/-- Source contract for `QecReproduction.steaneHz_rank` with the stated hypotheses. -/
lemma steaneHz_rank : steaneHz.rank = 3 := by
  apply le_antisymm
  · exact Matrix.rank_le_height steaneHz
  · have hle : steaneHzSub.rank ≤ steaneHz.rank := by
      simpa [steaneHzSub] using Matrix.rank_submatrix_le steaneHz id steaneHzCols
    rwa [steaneHzSub_rank] at hle

def steane3 : CssData (Fin 7) (Fin 3) (Fin 3) where
  hX := steaneHx
  hZ := steaneHz
  hcompat := steane_compat

/-- Source contract for `QecReproduction.steane3_encodedQubits` with the stated hypotheses. -/
lemma steane3_encodedQubits : steane3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 7 - steaneHx.rank - steaneHz.rank = 1
  rw [steaneHx_rank, steaneHz_rank]

def cssSteane3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssSteane3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssSteane3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssSteane3_support v).card := rfl

/-- Source contract for `QecReproduction.cssSteane3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssSteane3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssSteane3_low_weight_cases` with the stated hypotheses. -/
lemma cssSteane3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssSteane3_support z).card ≤ 2 := by simpa [cssSteane3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssSteane3_support z).card
  · left
    have hsupp : cssSteane3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssSteane3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssSteane3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssSteane3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssSteane3_support] using hmem
      rcases cssSteane3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssSteane3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssSteane3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssSteane3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssSteane3_support] using hmem
      rcases cssSteane3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssSteane3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssSteane3_support] using hmem
        rcases cssSteane3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssSteane3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssSteane3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssSteane3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssSteane3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssSteane3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssSteane3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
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
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.steane_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma steane_Hz_stab_of_low_weight (z : Fin 7 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : steaneHx *ᵥ z = 0) :
    ∃ a : Fin 3 → ZMod 2, steaneHzᵀ *ᵥ a = z := by
  rcases cssSteane3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 7,
      steaneHx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, steaneHzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 7, i ≠ j →
      steaneHx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, steaneHzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.steane_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma steane_Hx_stab_of_low_weight (x : Fin 7 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : steaneHz *ᵥ x = 0) :
    ∃ a : Fin 3 → ZMod 2, steaneHxᵀ *ᵥ a = x := by
  rcases cssSteane3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 7,
      steaneHz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, steaneHxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 7, i ≠ j →
      steaneHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, steaneHxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def steaneXLogical : Fin 7 → ZMod 2 := steanerow ({0, 1, 6} : Finset (Fin 7))
def steaneZLogical : Fin 7 → ZMod 2 := steanerow ({0, 1, 6} : Finset (Fin 7))

/-- Source contract for `QecReproduction.steaneXLogical_Hz` with the stated hypotheses. -/
lemma steaneXLogical_Hz : steaneHz *ᵥ steaneXLogical = 0 := by decide
/-- Source contract for `QecReproduction.steaneZLogical_Hx` with the stated hypotheses. -/
lemma steaneZLogical_Hx : steaneHx *ᵥ steaneZLogical = 0 := by decide
/-- Source contract for `QecReproduction.steaneXLogical_not_mem` with the stated hypotheses. -/
lemma steaneXLogical_not_mem : steaneXLogical ∉ LinearMap.range (Matrix.mulVecLin steaneHxᵀ) :=
  cssSteane3_not_mem_range_of_separator steaneHx steaneXLogical steaneZLogical steaneZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.steane3_cssDistance_eq_three` with the stated hypotheses. -/
lemma steane3_cssDistance_eq_three : cssDistance steane3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨steaneXLogical, 0, by simp, steaneXLogical_Hz, ?_, ?_⟩
    · intro h; exact steaneXLogical_not_mem h.1
    · decide
  · exact cssSteane3_cssDistance_ge_three_of_low_weight steane3
      (fun z hz hw => by
        rcases steane_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* steaneHz = steaneHzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose steaneHzᵀ a
        simpa [Matrix.mulVecLin_apply, steane3] using hvec.trans ha)
      (fun x hx hw => by
        rcases steane_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* steaneHx = steaneHxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose steaneHxᵀ a
        simpa [Matrix.mulVecLin_apply, steane3] using hvec.trans ha)

/-- Source contract for `QecReproduction.steane3_correctsUpTo_one` with the stated hypotheses. -/
theorem steane3_correctsUpTo_one : CorrectsUpTo (clause1Prog steane3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [steane3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.steane3_minimumWeightSound` with the stated hypotheses. -/
theorem steane3_minimumWeightSound : MinimumWeightSound (clause1Prog steane3) :=
  clause1Prog_minimumWeightSound steane3

end QecReproduction
