module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Punctured quantum Reed–Muller `[[15,1,3]]` as a Finite `CssData`

This file records the qpanda `make_reed_muller_15()` table as a CSS instance:
four X check rows and ten Z check rows.  It proves CSS compatibility, explicit
ranks `4/10`, `encodedQubits = 1`, finite distance `3` by excluding logicals
of weight at most two, and the finite decoder facts.

qpanda's own distance evidence is `Claimed / Citation` (source
`codes/catalog.py:99-118 @ de8b7054`).  The Lean distance theorem below is an
independent finite low-weight proof; it is not a general Reed–Muller family
proof and does not upgrade qpanda's citation status.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def rmhx0 : Finset (Fin 15) := {0, 2, 4, 6, 8, 10, 12, 14}
def rmhx1 : Finset (Fin 15) := {1, 2, 5, 6, 9, 10, 13, 14}
def rmhx2 : Finset (Fin 15) := {3, 4, 5, 6, 11, 12, 13, 14}
def rmhx3 : Finset (Fin 15) := {7, 8, 9, 10, 11, 12, 13, 14}

def rmhz0 : Finset (Fin 15) := {1, 2, 3, 4}
def rmhz1 : Finset (Fin 15) := {0, 2, 3, 5}
def rmhz2 : Finset (Fin 15) := {0, 1, 3, 6}
def rmhz3 : Finset (Fin 15) := {1, 2, 7, 8}
def rmhz4 : Finset (Fin 15) := {0, 2, 7, 9}
def rmhz5 : Finset (Fin 15) := {0, 1, 7, 10}
def rmhz6 : Finset (Fin 15) := {0, 1, 2, 3, 7, 11}
def rmhz7 : Finset (Fin 15) := {0, 3, 7, 12}
def rmhz8 : Finset (Fin 15) := {1, 3, 7, 13}
def rmhz9 : Finset (Fin 15) := {2, 3, 7, 14}

def rmrow (s : Finset (Fin 15)) : Fin 15 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def rmHx : Matrix (Fin 4) (Fin 15) (ZMod 2) :=
  ![rmrow rmhx0, rmrow rmhx1, rmrow rmhx2, rmrow rmhx3]

def rmHz : Matrix (Fin 10) (Fin 15) (ZMod 2) :=
  ![rmrow rmhz0, rmrow rmhz1, rmrow rmhz2, rmrow rmhz3, rmrow rmhz4,
    rmrow rmhz5, rmrow rmhz6, rmrow rmhz7, rmrow rmhz8, rmrow rmhz9]

/-- Source contract for `QecReproduction.rm_compat` with the stated hypotheses. -/
theorem rm_compat : rmHx * rmHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def rm15 : CssData (Fin 15) (Fin 4) (Fin 10) where
  hX := rmHx
  hZ := rmHz
  hcompat := rm_compat

example : rm15.numQubits = 15 := rfl

/-! ## Explicit ranks 4 and 10 -/

def rmHxCols : Fin 4 → Fin 15
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7

def rmHzCols : Fin 10 → Fin 15
  | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 8 | 4 => 9
  | 5 => 10 | 6 => 11 | 7 => 0 | 8 => 1 | 9 => 2

def rmHxSub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  rmHx.submatrix id rmHxCols

def rmHzSub : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
  rmHz.submatrix id rmHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.rmHxSub_det` with the stated hypotheses. -/
lemma rmHxSub_det : rmHxSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.rmHzSub_block` with the stated hypotheses. -/
lemma rmHzSub_block : rmHzSub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.rmHzSub_diag` with the stated hypotheses. -/
lemma rmHzSub_diag : ∀ i : Fin 10, rmHzSub i i = 1 := by
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.rmHzSub_det` with the stated hypotheses. -/
lemma rmHzSub_det : rmHzSub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular rmHzSub_block]
  simp [rmHzSub_diag]

/-- Source contract for `QecReproduction.rmHxSub_rank` with the stated hypotheses. -/
lemma rmHxSub_rank : rmHxSub.rank = 4 := by
  have hunit : IsUnit rmHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr rmHxSub_det
  calc
    rmHxSub.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num

/-- Source contract for `QecReproduction.rmHzSub_rank` with the stated hypotheses. -/
lemma rmHzSub_rank : rmHzSub.rank = 10 := by
  have hunit : IsUnit rmHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr rmHzSub_det
  calc
    rmHzSub.rank = Fintype.card (Fin 10) := Matrix.rank_of_isUnit _ hunit
    _ = 10 := by norm_num

/-- Source contract for `QecReproduction.rmHx_rank` with the stated hypotheses. -/
lemma rmHx_rank : rmHx.rank = 4 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rmHx
  · have hle : rmHxSub.rank ≤ rmHx.rank := by
      simpa [rmHxSub] using Matrix.rank_submatrix_le rmHx id rmHxCols
    rwa [rmHxSub_rank] at hle

/-- Source contract for `QecReproduction.rmHz_rank` with the stated hypotheses. -/
lemma rmHz_rank : rmHz.rank = 10 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rmHz
  · have hle : rmHzSub.rank ≤ rmHz.rank := by
      simpa [rmHzSub] using Matrix.rank_submatrix_le rmHz id rmHzCols
    rwa [rmHzSub_rank] at hle

/-- Source contract for `QecReproduction.rm15_encodedQubits` with the stated hypotheses. -/
lemma rm15_encodedQubits : rm15.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 15 - rmHx.rank - rmHz.rank = 1
  rw [rmHx_rank, rmHz_rank]

/-! ## Distance 3 -/

def cssReedMuller15_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssReedMuller15_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssReedMuller15_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssReedMuller15_support v).card := rfl

/-- Source contract for `QecReproduction.cssReedMuller15_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssReedMuller15_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssReedMuller15_low_weight_cases` with the stated hypotheses. -/
lemma cssReedMuller15_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssReedMuller15_support z).card ≤ 2 := by simpa [cssReedMuller15_bitWeight_eq_support_card] using hw
  interval_cases h : (cssReedMuller15_support z).card
  · left
    have hsupp : cssReedMuller15_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssReedMuller15_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssReedMuller15_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssReedMuller15_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssReedMuller15_support] using hmem
      rcases cssReedMuller15_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssReedMuller15_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssReedMuller15_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssReedMuller15_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssReedMuller15_support] using hmem
      rcases cssReedMuller15_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssReedMuller15_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssReedMuller15_support] using hmem
        rcases cssReedMuller15_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssReedMuller15_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssReedMuller15_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssReedMuller15_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssReedMuller15_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssReedMuller15_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssReedMuller15_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι]
    [Fintype κX] [Fintype κZ] (c : CssData ι κX κZ)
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
/-- Source contract for `QecReproduction.rm_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma rm_Hz_stab_of_low_weight (z : Fin 15 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : rmHx *ᵥ z = 0) :
    ∃ a : Fin 10 → ZMod 2, rmHzᵀ *ᵥ a = z := by
  rcases cssReedMuller15_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 15,
      rmHx *ᵥ Pi.single i (1 : ZMod 2) = 0 →
      ∃ a : Fin 10 → ZMod 2, rmHzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 15, i ≠ j →
      rmHx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 10 → ZMod 2, rmHzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.rm_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma rm_Hx_stab_of_low_weight (x : Fin 15 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : rmHz *ᵥ x = 0) :
    ∃ a : Fin 4 → ZMod 2, rmHxᵀ *ᵥ a = x := by
  rcases cssReedMuller15_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 15,
      rmHz *ᵥ Pi.single i (1 : ZMod 2) = 0 →
      ∃ a : Fin 4 → ZMod 2, rmHxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 15, i ≠ j →
      rmHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, rmHxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def rmXLogical : Fin 15 → ZMod 2 := rmrow Finset.univ
def rmZLogical : Fin 15 → ZMod 2 := rmrow ({0, 1, 2} : Finset (Fin 15))

/-- Source contract for `QecReproduction.rmXLogical_Hz` with the stated hypotheses. -/
lemma rmXLogical_Hz : rmHz *ᵥ rmXLogical = 0 := by decide
/-- Source contract for `QecReproduction.rmZLogical_Hx` with the stated hypotheses. -/
lemma rmZLogical_Hx : rmHx *ᵥ rmZLogical = 0 := by decide
/-- Source contract for `QecReproduction.rmZLogical_weight` with the stated hypotheses. -/
lemma rmZLogical_weight : bitWeight rmZLogical = 3 := by decide
/-- Source contract for `QecReproduction.rmZLogical_not_mem` with the stated hypotheses. -/
lemma rmZLogical_not_mem : rmZLogical ∉ LinearMap.range (Matrix.mulVecLin rmHzᵀ) :=
  cssReedMuller15_not_mem_range_of_separator rmHz rmZLogical rmXLogical rmXLogical_Hz (by decide)

/-- Source contract for `QecReproduction.cssReedMuller15_pauliWeight_zero_left` with the stated hypotheses. -/
lemma cssReedMuller15_pauliWeight_zero_left {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι]
    (z : ι → ZMod 2) : pauliWeight (0 : ι → ZMod 2) z = bitWeight z := by
  simp [pauliWeight, bitWeight]

/-- Source contract for `QecReproduction.rm15_cssDistance_eq_three` with the stated hypotheses. -/
lemma rm15_cssDistance_eq_three : cssDistance rm15 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨0, rmZLogical, rmZLogical_Hx, by simp, ?_, ?_⟩
    · intro h
      exact rmZLogical_not_mem h.2
    · rw [cssReedMuller15_pauliWeight_zero_left, rmZLogical_weight]
      norm_num
  · exact cssReedMuller15_cssDistance_ge_three_of_low_weight rm15
      (fun z hz hw => by
        rcases rm_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* rmHz = rmHzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose rmHzᵀ a
        simpa [Matrix.mulVecLin_apply, rm15] using hvec.trans ha)
      (fun x hx hw => by
        rcases rm_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* rmHx = rmHxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose rmHxᵀ a
        simpa [Matrix.mulVecLin_apply, rm15] using hvec.trans ha)

/-- Source contract for `QecReproduction.rm15_correctsUpTo_one` with the stated hypotheses. -/
theorem rm15_correctsUpTo_one : CorrectsUpTo (clause1Prog rm15) 1 := by
  apply clause1Prog_correctsUpTo
  rw [rm15_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.rm15_minimumWeightSound` with the stated hypotheses. -/
theorem rm15_minimumWeightSound : MinimumWeightSound (clause1Prog rm15) :=
  clause1Prog_minimumWeightSound rm15

end QecReproduction
