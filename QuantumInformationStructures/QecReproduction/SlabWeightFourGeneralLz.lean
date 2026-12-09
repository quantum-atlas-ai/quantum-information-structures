module

/-
# General-`Lz` weight-four exclusion and X-distance lower bound

This file starts the `Lz >= 2` extension of the boundary-layer weight-four
argument.  It records the exact lower face-incidence bounds:

* an `x`/`y` edge in the interior of the z range lies in at least four faces;
* a `z` edge lies in at least four faces;
* consequently an edge with exactly three incident faces must be a horizontal
  boundary-layer edge (`z = 0` or `z = Lz-1`).

The weight-four support counting, exact general cofacial criteria, the
single-boundary-layer reduction, the fixed-layer 2D classification and the
general `Lz >= 2` weight-four exclusion are completed in this file.  The final
`slab_dX_ge_five_general` theorem is the X-side structural lower bound with the
same logical-subspace condition as the `Lz = 2` result.
-/

public import QuantumInformationStructures.QecReproduction.SlabXDistantFour
public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction
public import QuantumInformationStructures.QecReproduction.SlabWeightFourGeneral

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open scoped BigOperators

namespace QecReproduction
namespace SlabWeightFourGeneralLz

open SlabFaceDegree
open SlabFaceIntersection
open SlabXDistantFour

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

noncomputable instance faceSet_decidablePred (f : OLFace Lx Ly Lz) :
    DecidablePred (fun e : OLEdge Lx Ly Lz => f ∈ faceSet e) :=
  fun e => Classical.dec (f ∈ faceSet e)

def internalZ (z : Fin Lz) : Prop :=
  0 < z.val ∧ z.val < Lz - 1

def boundaryZ (z : Fin Lz) : Prop :=
  z.val = 0 ∨ z.val = Lz - 1

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.boundaryZ_of_not_internal` with the stated hypotheses. -/
lemma boundaryZ_of_not_internal {Lz : Nat} {z : Fin Lz} (hLz : 2 ≤ Lz)
    (h : ¬ internalZ (Lz:=Lz) z) : boundaryZ (Lz:=Lz) z := by
  unfold internalZ at h
  unfold boundaryZ
  have hzlt := z.isLt
  by_cases h0 : z.val = 0
  · exact Or.inl h0
  · by_cases hl : z.val = Lz - 1
    · exact Or.inr hl
    · exfalso
      apply h
      constructor <;> omega

private def lowerIdx {Lz : Nat} (z : Fin Lz) (hz : 0 < z.val) (hlt : z.val < Lz - 1) :
    Fin (Lz - 1) :=
  ⟨z.val - 1, by omega⟩

private def upperIdx {Lz : Nat} (z : Fin Lz) (hlt : z.val < Lz - 1) : Fin (Lz - 1) :=
  ⟨z.val, hlt⟩

private lemma lowerIdx_succ {Lz : Nat} (z : Fin Lz) (hz : 0 < z.val)
    (hlt : z.val < Lz - 1) :
    olZSucc (Lz:=Lz) (lowerIdx z hz hlt) = z := by
  apply Fin.ext
  simp [olZSucc, lowerIdx]
  omega

private lemma upperIdx_z {Lz : Nat} (z : Fin Lz) (hlt : z.val < Lz - 1) :
    olZ (Lz:=Lz) (upperIdx z hlt) = z := by
  apply Fin.ext
  simp [olZ, upperIdx]

private lemma lowerIdx_ne_upperIdx {Lz : Nat} (z : Fin Lz) (hz : 0 < z.val)
    (hlt : z.val < Lz - 1) :
    lowerIdx z hz hlt ≠ upperIdx z hlt := by
  intro h
  have hv := congrArg Fin.val h
  simp [lowerIdx, upperIdx] at hv
  omega

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.faceSet_EX_card_ge_four_of_internal` with the stated hypotheses. -/
lemma faceSet_EX_card_ge_four_of_internal (_hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (_hLz : 2 ≤ Lz) {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    (hz : internalZ (Lz:=Lz) z) :
    4 ≤ (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEX x y z)).card := by
  rcases hz with ⟨hz0, hzlt⟩
  let i0 := lowerIdx z hz0 hzlt
  let i1 := upperIdx z hzlt
  let f1 : OLFace Lx Ly Lz := olFXY x y z
  let f2 : OLFace Lx Ly Lz := olFXY x (olPrevY (Ly:=Ly) y) z
  let f3 : OLFace Lx Ly Lz := olFXZ x y i0
  let f4 : OLFace Lx Ly Lz := olFXZ x y i1
  have hsub : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)) ⊆
      faceSet (olEX x y z) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_faceSet.mpr (olEX_mem_olFXY x y z)
    · exact mem_faceSet.mpr (by
        simp [f2, olFXY, olFaceBoundary, olEX, olNextY_prevY (Ly:=Ly) hLy y])
    · exact mem_faceSet.mpr (by
        rw [mem_olFXZ_boundary]
        right; right
        simpa [f3, i0, lowerIdx_succ z hz0 hzlt])
    · exact mem_faceSet.mpr (by
        rw [mem_olFXZ_boundary]
        left
        simpa [f4, i1, upperIdx_z z hzlt])
  have h12 : f1 ≠ f2 := by
    intro h
    simp [f1, f2, olFXY] at h
    exact olPrevY_ne (Ly:=Ly) hLy y h.symm
  have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFXZ]
  have h14 : f1 ≠ f4 := by simp [f1, f4, olFXY, olFXZ]
  have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFXZ]
  have h24 : f2 ≠ f4 := by simp [f2, f4, olFXY, olFXZ]
  have h34 : f3 ≠ f4 := by
    intro h
    simp [f3, f4, olFXZ] at h
    exact lowerIdx_ne_upperIdx z hz0 hzlt h
  have hcard : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have := Finset.card_le_card hsub
  simpa [hcard] using this

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.faceSet_EY_card_ge_four_of_internal` with the stated hypotheses. -/
lemma faceSet_EY_card_ge_four_of_internal (hLx : 3 ≤ Lx) (_hLy : 3 ≤ Ly)
    (_hLz : 2 ≤ Lz) {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    (hz : internalZ (Lz:=Lz) z) :
    4 ≤ (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEY x y z)).card := by
  rcases hz with ⟨hz0, hzlt⟩
  let i0 := lowerIdx z hz0 hzlt
  let i1 := upperIdx z hzlt
  let f1 : OLFace Lx Ly Lz := olFXY x y z
  let f2 : OLFace Lx Ly Lz := olFXY (olPrevX (Lx:=Lx) x) y z
  let f3 : OLFace Lx Ly Lz := olFYZ x y i0
  let f4 : OLFace Lx Ly Lz := olFYZ x y i1
  have hsub : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)) ⊆
      faceSet (olEY x y z) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_faceSet.mpr (by simp [f1, olFXY, olFaceBoundary, olEY])
    · exact mem_faceSet.mpr (by
        simpa [f2] using olEY_mem_olFXY_prev (Lx:=Lx) hLx x y z)
    · exact mem_faceSet.mpr (by
        rw [mem_olFYZ_boundary]
        right; right
        simpa [f3, i0, lowerIdx_succ z hz0 hzlt])
    · exact mem_faceSet.mpr (by
        rw [mem_olFYZ_boundary]
        left
        simpa [f4, i1, upperIdx_z z hzlt])
  have h12 : f1 ≠ f2 := by
    intro h
    simp [f1, f2, olFXY] at h
    exact olPrevX_ne (Lx:=Lx) hLx x h.symm
  have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFYZ]
  have h14 : f1 ≠ f4 := by simp [f1, f4, olFXY, olFYZ]
  have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFYZ]
  have h24 : f2 ≠ f4 := by simp [f2, f4, olFXY, olFYZ]
  have h34 : f3 ≠ f4 := by
    intro h
    simp [f3, f4, olFYZ] at h
    exact lowerIdx_ne_upperIdx z hz0 hzlt h
  have hcard : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have := Finset.card_le_card hsub
  simpa [hcard] using this

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.faceSet_EZ_card_ge_four` with the stated hypotheses. -/
lemma faceSet_EZ_card_ge_four (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)} :
    4 ≤ (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEZ x y i)).card := by
  let f1 : OLFace Lx Ly Lz := olFXZ x y i
  let f2 : OLFace Lx Ly Lz := olFXZ (olPrevX (Lx:=Lx) x) y i
  let f3 : OLFace Lx Ly Lz := olFYZ x y i
  let f4 : OLFace Lx Ly Lz := olFYZ x (olPrevY (Ly:=Ly) y) i
  have hsub : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)) ⊆
      faceSet (olEZ x y i) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_faceSet.mpr (by simp [f1, olFXZ, olFaceBoundary, olEZ])
    · exact mem_faceSet.mpr (by
        simpa [f2] using olEZ_mem_olFXZ_prev (Lx:=Lx) hLx x y i)
    · exact mem_faceSet.mpr (by simp [f3, olFYZ, olFaceBoundary, olEZ])
    · exact mem_faceSet.mpr (by
        simpa [f4] using olEZ_mem_olFYZ_prev (Ly:=Ly) hLy x y i)
  have h12 : f1 ≠ f2 := by
    intro h
    simp [f1, f2, olFXZ] at h
    exact olPrevX_ne (Lx:=Lx) hLx x h.symm
  have h13 : f1 ≠ f3 := by simp [f1, f3, olFXZ, olFYZ]
  have h14 : f1 ≠ f4 := by simp [f1, f4, olFXZ, olFYZ]
  have h23 : f2 ≠ f3 := by simp [f2, f3, olFXZ, olFYZ]
  have h24 : f2 ≠ f4 := by simp [f2, f4, olFXZ, olFYZ]
  have h34 : f3 ≠ f4 := by
    intro h
    simp [f3, f4, olFYZ] at h
    exact olPrevY_ne (Ly:=Ly) hLy y h.symm
  have hcard : ({f1, f2, f3, f4} : Finset (OLFace Lx Ly Lz)).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have := Finset.card_le_card hsub
  simpa [hcard] using this

/-- If a horizontal edge has exactly three incident faces, it lies on a
boundary z layer. -/
lemma horizontal_boundary_of_faceSet_card_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) {e : OLEdge Lx Ly Lz}
    (hcard : (faceSet e).card = 3) :
    (∃ (x : Fin Lx) (y : Fin Ly) (z : Fin Lz),
      boundaryZ (Lz:=Lz) z ∧ e = olEX x y z) ∨
    (∃ (x : Fin Lx) (y : Fin Ly) (z : Fin Lz),
      boundaryZ (Lz:=Lz) z ∧ e = olEY x y z) := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · by_cases hb : boundaryZ (Lz:=Lz) z
    · exact Or.inl ⟨x, y, z, hb, rfl⟩
    · exfalso
      have hI : internalZ (Lz:=Lz) z := by
        unfold boundaryZ at hb
        unfold internalZ
        have hzlt := z.isLt
        constructor <;> omega
      have h4 := faceSet_EX_card_ge_four_of_internal (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
        hLx hLy hLz (x:=x) (y:=y) hI
      have h3 : (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEX x y z)).card = 3 := by
        simpa only [olEX] using hcard
      omega
  · by_cases hb : boundaryZ (Lz:=Lz) z
    · exact Or.inr ⟨x, y, z, hb, rfl⟩
    · exfalso
      have hI : internalZ (Lz:=Lz) z := by
        unfold boundaryZ at hb
        unfold internalZ
        have hzlt := z.isLt
        constructor <;> omega
      have h4 := faceSet_EY_card_ge_four_of_internal (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
        hLx hLy hLz (x:=x) (y:=y) hI
      have h3 : (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEY x y z)).card = 3 := by
        simpa only [olEY] using hcard
      omega
  · have h4 := faceSet_EZ_card_ge_four (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy (x:=x) (y:=y) (i:=i)
    have h3 : (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (olEZ x y i)).card = 3 := by
      simpa only [olEZ] using hcard
    omega

end SlabWeightFourGeneralLz
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly Lz : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]

def support (v : OLEdge Lx Ly Lz → ZMod 2) : Finset (OLEdge Lx Ly Lz) :=
  Finset.univ.filter (fun e => v e ≠ 0)

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.support_card_eq_weight` with the stated hypotheses. -/
lemma support_card_eq_weight (v : OLEdge Lx Ly Lz → ZMod 2)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    (support v).card = 4 := by simpa only [support, olBitWeight] using hw

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.support_filter_eq_one` with the stated hypotheses. -/
lemma support_filter_eq_one (v : OLEdge Lx Ly Lz → ZMod 2) (f : OLFace Lx Ly Lz) :
    (support v).filter (fun e => f ∈ faceSet e) =
      (olFaceBoundary f).filter (fun e => v e = 1) := by
  ext e
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hfe⟩
    have hv1 : v e = 1 := by
      rcases ol_zmod_eq_zero_or_one (v e) with h0 | h1
      · exact False.elim (hv h0)
      · exact h1
    exact ⟨(mem_faceSet).mp hfe, hv1⟩
  · rintro ⟨hbe, hv1⟩
    exact ⟨by rw [hv1]; decide, (mem_faceSet).mpr hbe⟩

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.support_even` with the stated hypotheses. -/
lemma support_even (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (f : OLFace Lx Ly Lz) :
    Even ((support v).filter (fun e => f ∈ faceSet e)).card := by
  rw [support_filter_eq_one]
  exact face_even_of_hz_zero (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v hker f

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.faceBoundary_card_le_four` with the stated hypotheses. -/
lemma faceBoundary_card_le_four (f : OLFace Lx Ly Lz) :
    (olFaceBoundary f).card ≤ 4 := by
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩ <;>
    simp [olFaceBoundary] <;> exact Finset.card_le_four

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.face_inter_bound` with the stated hypotheses. -/
lemma face_inter_bound (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (f g : OLFace Lx Ly Lz) (hfg : f ≠ g) :
    (olFaceBoundary f ∩ olFaceBoundary g).card ≤ 1 :=
  olFaceBoundary_inter_card_le_one (Lx:=Lx) (Ly:=Ly) hLx hLy f g hfg

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.no_face_four` with the stated hypotheses. -/
lemma no_face_four (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hS : (support v).card = 4) :
    ∀ f : OLFace Lx Ly Lz,
      ((support v).filter (fun e => f ∈ faceSet e)).card ≠ 4 := by
  intro f hf4
  have hfilter_sub : (support v).filter (fun e => f ∈ faceSet e) ⊆ support v :=
    Finset.filter_subset _ _
  have hfilter_eq : (support v).filter (fun e => f ∈ faceSet e) = support v := by
    apply Finset.eq_of_subset_of_card_le hfilter_sub
    rw [hS, hf4]
  have hsub : support v ⊆ olFaceBoundary f := by
    intro e he
    have hfmem : e ∈ (support v).filter (fun e => f ∈ faceSet e) := by
      rw [hfilter_eq]; exact he
    exact (mem_faceSet).mp (Finset.mem_filter.mp hfmem).2
  have hsupp_eq : support v = olFaceBoundary f := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hS]
    exact faceBoundary_card_le_four f
  have hnonempty : 0 < (support v).card := by omega
  obtain ⟨e, heS⟩ := Finset.card_pos.mp hnonempty
  have hfe : f ∈ faceSet e := (mem_faceSet).mpr (hsub heS)
  have hcard3 : 3 ≤ (faceSet e).card :=
    faceSet_card_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hLz e
  have hnotsub : ¬ faceSet e ⊆ ({f} : Finset (OLFace Lx Ly Lz)) := by
    intro hsubsing
    have hle := Finset.card_le_card hsubsing
    simp at hle
    omega
  obtain ⟨g, hg, hgf⟩ := Finset.not_subset.mp hnotsub
  have hgne : g ≠ f := by simpa using hgf
  have hgeb : e ∈ olFaceBoundary g := (mem_faceSet).mp hg
  have hfilter_eq2 :
      (support v).filter (fun e' => g ∈ faceSet e') =
        olFaceBoundary f ∩ olFaceBoundary g := by
    ext x
    rw [Finset.mem_filter, hsupp_eq, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, (mem_faceSet).mp h.2⟩,
      fun h => ⟨h.1, (mem_faceSet).mpr h.2⟩⟩
  have hmem_inter : e ∈ olFaceBoundary f ∩ olFaceBoundary g :=
    Finset.mem_inter.mpr ⟨(mem_faceSet).mp hfe, hgeb⟩
  have hle1 : (olFaceBoundary f ∩ olFaceBoundary g).card ≤ 1 :=
    face_inter_bound hLx hLy f g (Ne.symm hgne)
  have hge1 : 1 ≤ (olFaceBoundary f ∩ olFaceBoundary g).card :=
    Finset.card_pos.mpr ⟨e, hmem_inter⟩
  have hcard1 : (olFaceBoundary f ∩ olFaceBoundary g).card = 1 := by omega
  have heven := support_even v hker g
  rw [hfilter_eq2, hcard1] at heven
  norm_num at heven



/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.weight_four_edges_degree_three` with the stated hypotheses. -/
lemma weight_four_edges_degree_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    ∀ e : OLEdge Lx Ly Lz, v e ≠ 0 → (faceSet e).card = 3 := by
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have hEven : ∀ f : OLFace Lx Ly Lz,
      Even ((S.filter (fun e => f ∈ faceSet e)).card) := by
    intro f
    simpa [S] using support_even v hker f
  have hno4 : ∀ f : OLFace Lx Ly Lz,
      ((S.filter (fun e => f ∈ faceSet e)).card) ≠ 4 := by
    intro f
    simpa [S] using no_face_four hLx hLy hLz v hker (by simpa [S] using hS) f
  intro e heS
  have heS' : e ∈ S := by simpa [S, support] using heS
  -- Each face containing e contains exactly one other support edge.
  have hcard_other : ∀ f ∈ faceSet e,
      ((S.filter (fun x => f ∈ faceSet x)).erase e).card = 1 := by
    intro f hf
    let T : Finset (OLEdge Lx Ly Lz) := S.filter (fun x => f ∈ faceSet x)
    have heT : e ∈ T := by
      simp [T, heS', hf]
    have hle : T.card ≤ 4 := by
      have hsub : T ⊆ S := by
        intro x hx; exact (Finset.mem_filter.mp hx).1
      have := Finset.card_le_card hsub
      simpa [T, hS] using this
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨e, heT⟩
    have hev := hEven f
    have hne4 := hno4 f
    have hT2 : T.card = 2 := by
      have hmod : T.card % 2 = 0 := Nat.even_iff.mp hev
      have hle' : T.card ≤ 4 := hle
      interval_cases T.card
      · norm_num at hmod
      · rfl
      · norm_num at hmod
      · exact False.elim (hne4 rfl)
    rw [Finset.card_erase_of_mem heT, hT2]
  have hexists : ∀ f, f ∈ faceSet e →
      ∃ x, ((S.filter (fun x => f ∈ faceSet x)).erase e) = {x} := by
    intro f hf
    exact Finset.card_eq_one.mp (hcard_other f hf)
  let other : ∀ f, f ∈ faceSet e → OLEdge Lx Ly Lz :=
    fun f hf => Classical.choose (hexists f hf)
  have hother_spec : ∀ f hf,
      ((S.filter (fun x => f ∈ faceSet x)).erase e) = {other f hf} :=
    fun f hf => Classical.choose_spec (hexists f hf)
  have other_mem : ∀ f hf, other f hf ∈ S.erase e := by
    intro f hf
    have hset := hother_spec f hf
    have hmem : other f hf ∈ (S.filter (fun x => f ∈ faceSet x)).erase e := by
      rw [hset]; simp
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hmem).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).1⟩
  have other_face : ∀ f hf, f ∈ faceSet (other f hf) := by
    intro f hf
    have hset := hother_spec f hf
    have hmem : other f hf ∈ (S.filter (fun x => f ∈ faceSet x)).erase e := by
      rw [hset]; simp
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
  -- The map from faces through e to the other support edge is injective.
  have hinj : Function.Injective
      (fun f : {f // f ∈ faceSet e} => other f.1 f.2) := by
    intro f g hfg
    by_contra hne
    have hf_e : e ∈ olFaceBoundary f.1 := (mem_faceSet).mp f.2
    have hg_e : e ∈ olFaceBoundary g.1 := (mem_faceSet).mp g.2
    have hf_x : other f.1 f.2 ∈ olFaceBoundary f.1 :=
      (mem_faceSet).mp (other_face f.1 f.2)
    have hg_x : other g.1 g.2 ∈ olFaceBoundary g.1 :=
      (mem_faceSet).mp (other_face g.1 g.2)
    have hxne : other f.1 f.2 ≠ e :=
      (Finset.mem_erase.mp (other_mem f.1 f.2)).1
    have hxsub : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly Lz)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · apply Finset.mem_inter.mpr
        constructor
        · exact hf_x
        · simpa [hfg] using hg_x
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly Lz)).card = 2 := by
      exact Finset.card_pair (Ne.symm hxne)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hxsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound hLx hLy f.1 g.1 (by simpa using hne)
    omega
  let Fs : Finset {f // f ∈ faceSet e} := (faceSet e).attach
  let I : Finset (OLEdge Lx Ly Lz) := Fs.image (fun f => other f.1 f.2)
  have hIcard : I.card = Fs.card :=
    Finset.card_image_of_injective Fs hinj
  have hIsub : I ⊆ S.erase e := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    exact other_mem f.1 f.2
  have hle3 : (faceSet e).card ≤ 3 := by
    calc
      (faceSet e).card = Fs.card := by simp [Fs]
      _ = I.card := hIcard.symm
      _ ≤ (S.erase e).card := Finset.card_le_card hIsub
      _ = 3 := by rw [Finset.card_erase_of_mem heS', hS]
  have hge3 : 3 ≤ (faceSet e).card := faceSet_card_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hLz e
  omega



end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- The total face incidence sum of a weight-four kernel support is twelve. -/
lemma weight_four_incidence_twelve (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    (∑ e ∈ support v, (faceSet e).card) = 12 := by
  have hdeg := weight_four_edges_degree_three hLx hLy hLz v hker hw
  calc
    (∑ e ∈ support v, (faceSet e).card)
        = ∑ e ∈ support v, 3 := by
          apply Finset.sum_congr rfl
          intro e he
          have hve : v e ≠ 0 := by simpa [support] using he
          exact hdeg e hve
    _ = 3 * (support v).card := by simp [Finset.sum_const, mul_comm]
    _ = 12 := by
      rw [support_card_eq_weight v hw]

/-- Every edge in a weight-four kernel support is a horizontal edge on a
boundary z layer. -/
lemma weight_four_support_boundary_horizontal (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    ∀ e : OLEdge Lx Ly Lz, v e ≠ 0 →
      (∃ (x : Fin Lx) (y : Fin Ly) (z : Fin Lz),
        boundaryZ (Lz:=Lz) z ∧ e = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly) (z : Fin Lz),
        boundaryZ (Lz:=Lz) z ∧ e = olEY x y z) := by
  intro e he
  have h3 : (faceSet e).card = 3 :=
    weight_four_edges_degree_three hLx hLy hLz v hker hw e he
  exact horizontal_boundary_of_faceSet_card_three hLx hLy hLz h3

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

def zAdjacent (z z' : Fin Lz) : Prop :=
  ∃ i : Fin (Lz - 1),
    (z = olZ (Lz:=Lz) i ∧ z' = olZSucc (Lz:=Lz) i) ∨
    (z' = olZ (Lz:=Lz) i ∧ z = olZSucc (Lz:=Lz) i)

def cofacial (e e' : OLEdge Lx Ly Lz) : Prop :=
  ∃ f : OLFace Lx Ly Lz, e ∈ olFaceBoundary f ∧ e' ∈ olFaceBoundary f

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.EX_mem_FXY_general` with the stated hypotheses. -/
lemma EX_mem_FXY_general (x x0 : Fin Lx) (y y0 : Fin Ly) (z z0 : Fin Lz) :
    olEX x y z ∈ olFaceBoundary (olFXY x0 y0 z0) ↔
      x = x0 ∧ z = z0 ∧ (y = y0 ∨ y = olNextY (Ly:=Ly) y0) := by
  rw [mem_olFXY_boundary]
  constructor
  · rintro (h | h | h | h)
    · have hc := (olEX_inj).mp h
      exact ⟨hc.1, hc.2.2, Or.inl hc.2.1⟩
    · simp [olEX, olEY] at h
    · have hc := (olEX_inj).mp h
      exact ⟨hc.1, hc.2.2, Or.inr hc.2.1⟩
    · simp [olEX, olEY] at h
  · rintro ⟨hx, hz, hy | hy⟩
    · left; simp [olEX, hx, hz, hy]
    · right; right; simp [olEX, hx, hz, hy]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.EY_mem_FXY_general` with the stated hypotheses. -/
lemma EY_mem_FXY_general (x x0 : Fin Lx) (y y0 : Fin Ly) (z z0 : Fin Lz) :
    olEY x y z ∈ olFaceBoundary (olFXY x0 y0 z0) ↔
      y = y0 ∧ z = z0 ∧ (x = x0 ∨ x = olNextX (Lx:=Lx) x0) := by
  rw [mem_olFXY_boundary]
  constructor
  · rintro (h | h | h | h)
    · simp [olEY, olEX] at h
    · have hc := (olEY_inj).mp h
      exact ⟨hc.2.1, hc.2.2, Or.inr hc.1⟩
    · simp [olEY, olEX] at h
    · have hc := (olEY_inj).mp h
      exact ⟨hc.2.1, hc.2.2, Or.inl hc.1⟩
  · rintro ⟨hy, hz, hx | hx⟩
    · right; right; simp [olEY, hx, hy, hz]
    · right; left; simp [olEY, hx, hy, hz]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.EX_mem_FXZ_general` with the stated hypotheses. -/
lemma EX_mem_FXZ_general (x x0 : Fin Lx) (y y0 : Fin Ly) (z : Fin Lz)
    (i : Fin (Lz - 1)) :
    olEX x y z ∈ olFaceBoundary (olFXZ x0 y0 i) ↔
      x = x0 ∧ y = y0 ∧ (z = olZ i ∨ z = olZSucc i) := by
  rw [mem_olFXZ_boundary]
  constructor
  · rintro (h | h | h | h)
    · have hc := (olEX_inj).mp h
      exact ⟨hc.1, hc.2.1, Or.inl hc.2.2⟩
    · simp [olEX, olEZ] at h
    · have hc := (olEX_inj).mp h
      exact ⟨hc.1, hc.2.1, Or.inr hc.2.2⟩
    · simp [olEX, olEZ] at h
  · rintro ⟨hx, hy, hz | hz⟩
    · left; simp [olEX, hx, hy, hz]
    · right; right; simp [olEX, hx, hy, hz]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.EY_mem_FYZ_general` with the stated hypotheses. -/
lemma EY_mem_FYZ_general (x x0 : Fin Lx) (y y0 : Fin Ly) (z : Fin Lz)
    (i : Fin (Lz - 1)) :
    olEY x y z ∈ olFaceBoundary (olFYZ x0 y0 i) ↔
      x = x0 ∧ y = y0 ∧ (z = olZ i ∨ z = olZSucc i) := by
  rw [mem_olFYZ_boundary]
  constructor
  · rintro (h | h | h | h)
    · have hc := (olEY_inj).mp h
      exact ⟨hc.1, hc.2.1, Or.inl hc.2.2⟩
    · simp [olEY, olEZ] at h
    · have hc := (olEY_inj).mp h
      exact ⟨hc.1, hc.2.1, Or.inr hc.2.2⟩
    · simp [olEY, olEZ] at h
  · rintro ⟨hx, hy, hz | hz⟩
    · left; simp [olEY, hx, hy, hz]
    · right; right; simp [olEY, hx, hy, hz]

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.FXY_y_relation` with the stated hypotheses. -/
lemma FXY_y_relation (hLy : 3 ≤ Ly) {y y' y0 : Fin Ly}
    (hy : y = y0 ∨ y = olNextY (Ly:=Ly) y0)
    (hy' : y' = y0 ∨ y' = olNextY (Ly:=Ly) y0) :
    y' = y ∨ y' = olPrevY (Ly:=Ly) y ∨ y' = olNextY (Ly:=Ly) y := by
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · left; rw [hy, hy']
  · right; right; rw [hy', hy]
  · right; left; rw [hy', hy, olPrevY_nextY (Ly:=Ly) hLy y0]
  · left; rw [hy, hy']

/-- Forward half of the general-`Lz` x-x cofacial coordinate criterion. -/
lemma cofacial_EX_EX_general_forward (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (hc : cofacial (olEX x y z) (olEX x' y' z')) :
    x = x' ∧
      ((z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y ∨ y' = olNextY (Ly:=Ly) y)) ∨
        (y = y' ∧ zAdjacent (Lz:=Lz) z z')) := by
  rcases hc with ⟨f, h1, h2⟩
  rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
  · change olEX x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
    change olEX x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
    obtain ⟨hx, hz, hy⟩ := (EX_mem_FXY_general x x0 y y0 z z0).mp h1
    obtain ⟨hx', hz', hy'⟩ := (EX_mem_FXY_general x' x0 y' y0 z' z0).mp h2
    exact ⟨hx.trans hx'.symm,
      Or.inl ⟨hz.trans hz'.symm, FXY_y_relation hLy hy hy'⟩⟩
  · change olEX x y z ∈ olFaceBoundary (olFXZ x0 y0 i0) at h1
    change olEX x' y' z' ∈ olFaceBoundary (olFXZ x0 y0 i0) at h2
    obtain ⟨hx, hy, hz⟩ := (EX_mem_FXZ_general x x0 y y0 z i0).mp h1
    obtain ⟨hx', hy', hz'⟩ := (EX_mem_FXZ_general x' x0 y' y0 z' i0).mp h2
    refine ⟨hx.trans hx'.symm, ?_⟩
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact Or.inl ⟨hz.trans hz'.symm, Or.inl (hy'.trans hy.symm)⟩
    · exact Or.inr ⟨hy.trans hy'.symm, ⟨i0, Or.inl ⟨hz, hz'⟩⟩⟩
    · exact Or.inr ⟨hy.trans hy'.symm, ⟨i0, Or.inr ⟨hz', hz⟩⟩⟩
    · exact Or.inl ⟨hz.trans hz'.symm, Or.inl (hy'.trans hy.symm)⟩
  · exfalso
    change olEX x y z ∈ olFaceBoundary (olFYZ x0 y0 i0) at h1
    rw [mem_olFYZ_boundary] at h1
    simp [olEX, olEY, olEZ] at h1

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Forward half of the general-`Lz` x-y cofacial coordinate criterion. -/
lemma cofacial_EX_EY_general_forward (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (hc : cofacial (olEX x y z) (olEY x' y' z')) :
    z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y) ∧
      (x' = x ∨ x' = olNextX (Lx:=Lx) x) := by
  rcases hc with ⟨f, h1, h2⟩
  rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
  · change olEX x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
    change olEY x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
    obtain ⟨hx, hz, hy⟩ := (EX_mem_FXY_general x x0 y y0 z z0).mp h1
    obtain ⟨hy', hz', hx'⟩ := (EY_mem_FXY_general x' x0 y' y0 z' z0).mp h2
    refine ⟨hz.trans hz'.symm, ?_, ?_⟩
    · rcases hy with rfl | rfl
      · exact Or.inl hy'
      · exact Or.inr (hy'.trans (olPrevY_nextY (Ly:=Ly) hLy y0).symm)
    · rcases hx' with hx' | hx'
      · exact Or.inl (hx'.trans hx.symm)
      · exact Or.inr (hx'.trans (congrArg (olNextX (Lx:=Lx)) hx.symm))
  · exfalso
    change olEY x' y' z' ∈ olFaceBoundary (olFXZ x0 y0 i0) at h2
    rw [mem_olFXZ_boundary] at h2
    simp [olEY, olEX, olEZ] at h2
  · exfalso
    change olEX x y z ∈ olFaceBoundary (olFYZ x0 y0 i0) at h1
    rw [mem_olFYZ_boundary] at h1
    simp [olEX, olEY, olEZ] at h1

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Reverse half of the general-`Lz` x-x cofacial criterion. -/
lemma cofacial_EX_EX_general_reverse (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (h : x = x' ∧
      ((z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y ∨
        y' = olNextY (Ly:=Ly) y)) ∨
        (y = y' ∧ zAdjacent (Lz:=Lz) z z'))) :
    cofacial (olEX x y z) (olEX x' y' z') := by
  rcases h with ⟨hx, hsame | ⟨hy, hzadj⟩⟩
  · rcases hsame with ⟨hz, hy' | hy' | hy'⟩
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact olEX_mem_olFXY x y z
      · rw [← hx, hy', ← hz]
        exact olEX_mem_olFXY x y z
    · refine ⟨olFXY x (olPrevY (Ly:=Ly) y) z, ?_, ?_⟩
      · exact (EX_mem_FXY_general x x y (olPrevY (Ly:=Ly) y) z z).mpr
          ⟨rfl, rfl, Or.inr (olNextY_prevY (Ly:=Ly) hLy y).symm⟩
      · rw [← hx, hy', ← hz]
        exact (EX_mem_FXY_general x x (olPrevY (Ly:=Ly) y)
          (olPrevY (Ly:=Ly) y) z z).mpr ⟨rfl, rfl, Or.inl rfl⟩
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact olEX_mem_olFXY x y z
      · rw [← hx, hy', ← hz]
        exact (EX_mem_FXY_general x x (olNextY y) y z z).mpr
          ⟨rfl, rfl, Or.inr rfl⟩
  · rcases hzadj with ⟨i, hzi | hzi⟩
    · refine ⟨olFXZ x y i, ?_, ?_⟩
      · exact (EX_mem_FXZ_general x x y y z i).mpr
          ⟨rfl, rfl, Or.inl hzi.1⟩
      · rw [← hx, ← hy]
        exact (EX_mem_FXZ_general x x y y z' i).mpr
          ⟨rfl, rfl, Or.inr hzi.2⟩
    · refine ⟨olFXZ x y i, ?_, ?_⟩
      · exact (EX_mem_FXZ_general x x y y z i).mpr
          ⟨rfl, rfl, Or.inr hzi.2⟩
      · rw [← hx, ← hy]
        exact (EX_mem_FXZ_general x x y y z' i).mpr
          ⟨rfl, rfl, Or.inl hzi.1⟩

/-- Exact general-`Lz` x-x cofacial coordinate criterion. -/
theorem cofacial_EX_EX_general (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz) :
    cofacial (olEX x y z) (olEX x' y' z') ↔
      x = x' ∧
        ((z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y ∨
          y' = olNextY (Ly:=Ly) y)) ∨
          (y = y' ∧ zAdjacent (Lz:=Lz) z z')) :=
  ⟨cofacial_EX_EX_general_forward hLy x x' y y' z z',
    cofacial_EX_EX_general_reverse hLy x x' y y' z z'⟩

/-- Reverse half of the general-`Lz` x-y cofacial criterion. -/
lemma cofacial_EX_EY_general_reverse (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (h : z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y) ∧
      (x' = x ∨ x' = olNextX (Lx:=Lx) x)) :
    cofacial (olEX x y z) (olEY x' y' z') := by
  rcases h with ⟨hz, hy, hx⟩
  have hyEX : y = y' ∨ y = olNextY (Ly:=Ly) y' := by
    rcases hy with hy | hy
    · exact Or.inl hy.symm
    · right
      rw [hy]
      exact (olNextY_prevY (Ly:=Ly) hLy y).symm
  refine ⟨olFXY x y' z, ?_, ?_⟩
  · exact (EX_mem_FXY_general x x y y' z z).mpr
      ⟨rfl, rfl, hyEX⟩
  · rw [← hz]
    exact (EY_mem_FXY_general x' x y' y' z z).mpr
      ⟨rfl, rfl, hx⟩

/-- Exact general-`Lz` x-y cofacial coordinate criterion. -/
theorem cofacial_EX_EY_general (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz) :
    cofacial (olEX x y z) (olEY x' y' z') ↔
      z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y) ∧
        (x' = x ∨ x' = olNextX (Lx:=Lx) x) :=
  ⟨cofacial_EX_EY_general_forward hLy x x' y y' z z',
    cofacial_EX_EY_general_reverse hLy x x' y y' z z'⟩

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.FXY_x_relation` with the stated hypotheses. -/
lemma FXY_x_relation (hLx : 3 ≤ Lx) {x x' x0 : Fin Lx}
    (hx : x = x0 ∨ x = olNextX (Lx:=Lx) x0)
    (hx' : x' = x0 ∨ x' = olNextX (Lx:=Lx) x0) :
    x' = x ∨ x' = olPrevX (Lx:=Lx) x ∨ x' = olNextX (Lx:=Lx) x := by
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · left; rw [hx, hx']
  · right; right; rw [hx', hx]
  · right; left; rw [hx', hx, olPrevX_nextX (Lx:=Lx) hLx x0]
  · left; rw [hx, hx']

/-- Forward half of the general-`Lz` y-y cofacial coordinate criterion. -/
lemma cofacial_EY_EY_general_forward (hLx : 3 ≤ Lx)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (hc : cofacial (olEY x y z) (olEY x' y' z')) :
    y = y' ∧
      ((z = z' ∧ (x' = x ∨ x' = olPrevX (Lx:=Lx) x ∨
        x' = olNextX (Lx:=Lx) x)) ∨
        (x = x' ∧ zAdjacent (Lz:=Lz) z z')) := by
  rcases hc with ⟨f, h1, h2⟩
  rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
  · change olEY x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
    change olEY x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
    obtain ⟨hy, hz, hx⟩ := (EY_mem_FXY_general x x0 y y0 z z0).mp h1
    obtain ⟨hy', hz', hx'⟩ := (EY_mem_FXY_general x' x0 y' y0 z' z0).mp h2
    exact ⟨hy.trans hy'.symm,
      Or.inl ⟨hz.trans hz'.symm, FXY_x_relation hLx hx hx'⟩⟩
  · exfalso
    change olEY x y z ∈ olFaceBoundary (olFXZ x0 y0 i0) at h1
    rw [mem_olFXZ_boundary] at h1
    simp [olEY, olEX, olEZ] at h1
  · change olEY x y z ∈ olFaceBoundary (olFYZ x0 y0 i0) at h1
    change olEY x' y' z' ∈ olFaceBoundary (olFYZ x0 y0 i0) at h2
    obtain ⟨hx, hy, hz⟩ := (EY_mem_FYZ_general x x0 y y0 z i0).mp h1
    obtain ⟨hx', hy', hz'⟩ := (EY_mem_FYZ_general x' x0 y' y0 z' i0).mp h2
    refine ⟨hy.trans hy'.symm, ?_⟩
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · exact Or.inl ⟨hz.trans hz'.symm, Or.inl (hx'.trans hx.symm)⟩
    · exact Or.inr ⟨hx.trans hx'.symm, ⟨i0, Or.inl ⟨hz, hz'⟩⟩⟩
    · exact Or.inr ⟨hx.trans hx'.symm, ⟨i0, Or.inr ⟨hz', hz⟩⟩⟩
    · exact Or.inl ⟨hz.trans hz'.symm, Or.inl (hx'.trans hx.symm)⟩

/-- Reverse half of the general-`Lz` y-y cofacial criterion. -/
lemma cofacial_EY_EY_general_reverse (hLx : 3 ≤ Lx)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz)
    (h : y = y' ∧
      ((z = z' ∧ (x' = x ∨ x' = olPrevX (Lx:=Lx) x ∨
        x' = olNextX (Lx:=Lx) x)) ∨
        (x = x' ∧ zAdjacent (Lz:=Lz) z z'))) :
    cofacial (olEY x y z) (olEY x' y' z') := by
  rcases h with ⟨hy, hsame | ⟨hx, hzadj⟩⟩
  · rcases hsame with ⟨hz, hx' | hx' | hx'⟩
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact (EY_mem_FXY_general x x y y z z).mpr
          ⟨rfl, rfl, Or.inl rfl⟩
      · rw [← hy, hx', ← hz]
        exact (EY_mem_FXY_general x x y y z z).mpr
          ⟨rfl, rfl, Or.inl rfl⟩
    · refine ⟨olFXY (olPrevX (Lx:=Lx) x) y z, ?_, ?_⟩
      · exact (EY_mem_FXY_general x (olPrevX (Lx:=Lx) x) y y z z).mpr
          ⟨rfl, rfl, Or.inr (olNextX_prevX (Lx:=Lx) hLx x).symm⟩
      · rw [← hy, hx', ← hz]
        exact (EY_mem_FXY_general (olPrevX (Lx:=Lx) x)
          (olPrevX (Lx:=Lx) x) y y z z).mpr ⟨rfl, rfl, Or.inl rfl⟩
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact (EY_mem_FXY_general x x y y z z).mpr
          ⟨rfl, rfl, Or.inl rfl⟩
      · rw [← hy, hx', ← hz]
        exact (EY_mem_FXY_general (olNextX (Lx:=Lx) x) x y y z z).mpr
          ⟨rfl, rfl, Or.inr rfl⟩
  · rcases hzadj with ⟨i, hzi | hzi⟩
    · refine ⟨olFYZ x y i, ?_, ?_⟩
      · exact (EY_mem_FYZ_general x x y y z i).mpr
          ⟨rfl, rfl, Or.inl hzi.1⟩
      · rw [← hy, ← hx]
        exact (EY_mem_FYZ_general x x y y z' i).mpr
          ⟨rfl, rfl, Or.inr hzi.2⟩
    · refine ⟨olFYZ x y i, ?_, ?_⟩
      · exact (EY_mem_FYZ_general x x y y z i).mpr
          ⟨rfl, rfl, Or.inr hzi.2⟩
      · rw [← hy, ← hx]
        exact (EY_mem_FYZ_general x x y y z' i).mpr
          ⟨rfl, rfl, Or.inl hzi.1⟩

/-- Exact general-`Lz` y-y cofacial coordinate criterion. -/
theorem cofacial_EY_EY_general (hLx : 3 ≤ Lx)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin Lz) :
    cofacial (olEY x y z) (olEY x' y' z') ↔
      y = y' ∧
        ((z = z' ∧ (x' = x ∨ x' = olPrevX (Lx:=Lx) x ∨
          x' = olNextX (Lx:=Lx) x)) ∨
          (x = x' ∧ zAdjacent (Lz:=Lz) z z')) :=
  ⟨cofacial_EY_EY_general_forward hLx x x' y y' z z',
    cofacial_EY_EY_general_reverse hLx x x' y y' z z'⟩

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Every two distinct edges in a weight-four kernel support share a face. -/
lemma weight_four_support_pairwise_cofacial (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    ∀ e e' : OLEdge Lx Ly Lz, e ∈ support v → e' ∈ support v → e ≠ e' →
      cofacial e e' := by
  intro e e' he he' hne
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have heS : e ∈ S := by simpa [S] using he
  have heS' : e' ∈ S := by simpa [S] using he'
  have hve : v e ≠ 0 := (Finset.mem_filter.mp heS).2
  have hdeg : (faceSet e).card = 3 :=
    weight_four_edges_degree_three hLx hLy hLz v hker hw e hve
  by_contra hcof
  let T : OLFace Lx Ly Lz → Finset (OLEdge Lx Ly Lz) :=
    fun f => S.filter (fun x => f ∈ faceSet x)
  have hT2 : ∀ f ∈ faceSet e, (T f).card = 2 := by
    intro f hf
    have hsub : T f ⊆ S := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hle : (T f).card ≤ 4 := by
      have := Finset.card_le_card hsub
      simpa [S, hS] using this
    have heT : e ∈ T f := by
      simp [T, heS, hf]
    have hpos : 0 < (T f).card := Finset.card_pos.mpr ⟨e, heT⟩
    have hev : Even (T f).card := by
      have := support_even v hker f
      simpa [T, S] using this
    have hno4 : (T f).card ≠ 4 := by
      have := no_face_four hLx hLy hLz v hker hS f
      simpa [T, S] using this
    let n := (T f).card
    have hnle : n ≤ 4 := by simpa [n] using hle
    have hnpos : 0 < n := by simpa [n] using hpos
    have hnmod : n % 2 = 0 := by simpa [n] using Nat.even_iff.mp hev
    have hno4n : n ≠ 4 := by simpa [n] using hno4
    have hn2 : n = 2 := by
      interval_cases n <;> simp_all
    simpa [n] using hn2
  have hotherCard : ∀ f (hf : f ∈ faceSet e), ((T f).erase e).card = 1 := by
    intro f hf
    have heT : e ∈ T f := by simp [T, heS, hf]
    rw [Finset.card_erase_of_mem heT, hT2 f hf]
  let other : ∀ f, f ∈ faceSet e → OLEdge Lx Ly Lz :=
    fun f hf => Classical.choose (Finset.card_eq_one.mp (hotherCard f hf))
  have other_spec : ∀ f hf, (T f).erase e = {other f hf} :=
    fun f hf => Classical.choose_spec (Finset.card_eq_one.mp (hotherCard f hf))
  have other_mem_T : ∀ f hf, other f hf ∈ T f := by
    intro f hf
    have hmem : other f hf ∈ (T f).erase e := by
      rw [other_spec f hf]; simp
    exact (Finset.mem_erase.mp hmem).2
  have other_ne_e : ∀ f hf, other f hf ≠ e := by
    intro f hf
    have hmem : other f hf ∈ (T f).erase e := by
      rw [other_spec f hf]; simp
    exact (Finset.mem_erase.mp hmem).1
  have other_ne_e' : ∀ f hf, other f hf ≠ e' := by
    intro f hf hEq
    have hmemT : e' ∈ T f := by simpa [hEq] using other_mem_T f hf
    have hfe' : f ∈ faceSet e' := (Finset.mem_filter.mp hmemT).2
    have hfe : e ∈ olFaceBoundary f := (mem_faceSet).mp hf
    have hbe' : e' ∈ olFaceBoundary f := (mem_faceSet).mp hfe'
    exact hcof ⟨f, hfe, hbe'⟩
  have hinj : Function.Injective
      (fun f : {f // f ∈ faceSet e} => other f.1 f.2) := by
    intro f g hfg
    by_contra hnefg
    have hfne : f.1 ≠ g.1 := by
      intro h; exact hnefg (Subtype.ext h)
    have hf_e : e ∈ olFaceBoundary f.1 := (mem_faceSet).mp f.2
    have hg_e : e ∈ olFaceBoundary g.1 := (mem_faceSet).mp g.2
    have hf_o : other f.1 f.2 ∈ olFaceBoundary f.1 :=
      (mem_faceSet).mp ((Finset.mem_filter.mp (other_mem_T f.1 f.2)).2)
    have hg_o : other g.1 g.2 ∈ olFaceBoundary g.1 :=
      (mem_faceSet).mp ((Finset.mem_filter.mp (other_mem_T g.1 g.2)).2)
    have ho_ne_e : other f.1 f.2 ≠ e := other_ne_e f.1 f.2
    have hsub : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly Lz)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · refine Finset.mem_inter.mpr ⟨hf_o, ?_⟩
        simpa [hfg] using hg_o
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly Lz)).card = 2 :=
      Finset.card_pair (Ne.symm ho_ne_e)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound hLx hLy f.1 g.1 hfne
    omega
  let Fs : Finset {f // f ∈ faceSet e} := (faceSet e).attach
  let I : Finset (OLEdge Lx Ly Lz) := Fs.image (fun f => other f.1 f.2)
  have hIcard : I.card = 3 := by
    calc
      I.card = Fs.card := Finset.card_image_of_injective Fs hinj
      _ = (faceSet e).card := by simp [Fs]
      _ = 3 := hdeg
  have hIsub : I ⊆ (S.erase e).erase e' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    have hxT := other_mem_T f.1 f.2
    have hxS : other f.1 f.2 ∈ S := (Finset.mem_filter.mp hxT).1
    have hxne_e : other f.1 f.2 ≠ e := other_ne_e f.1 f.2
    have hxne_e' : other f.1 f.2 ≠ e' := other_ne_e' f.1 f.2
    exact Finset.mem_erase.mpr ⟨hxne_e', Finset.mem_erase.mpr ⟨hxne_e, hxS⟩⟩
  have htarget : ((S.erase e).erase e').card = 2 := by
    have he'in : e' ∈ S.erase e := Finset.mem_erase.mpr ⟨Ne.symm hne, heS'⟩
    rw [Finset.card_erase_of_mem he'in, Finset.card_erase_of_mem heS, hS]
  have hle := Finset.card_le_card hIsub
  rw [hIcard, htarget] at hle
  omega

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.cofacial_comm` with the stated hypotheses. -/
lemma cofacial_comm {e e' : OLEdge Lx Ly Lz} :
    cofacial e e' ↔ cofacial e' e := by
  constructor <;> rintro ⟨f, h1, h2⟩ <;> exact ⟨f, h2, h1⟩

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.zAdjacent_val` with the stated hypotheses. -/
lemma zAdjacent_val {z z' : Fin Lz} (h : zAdjacent (Lz:=Lz) z z') :
    z.val + 1 = z'.val ∨ z'.val + 1 = z.val := by
  rcases h with ⟨i, h | h⟩
  · left; rw [h.1, h.2]; simp [olZ, olZSucc]
  · right; rw [h.1, h.2]; simp [olZ, olZSucc]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.not_zAdjacent_boundary` with the stated hypotheses. -/
lemma not_zAdjacent_boundary (hLz : 3 ≤ Lz)
    {z z' : Fin Lz} (hz : boundaryZ (Lz:=Lz) z) (hz' : boundaryZ (Lz:=Lz) z') :
    ¬ zAdjacent (Lz:=Lz) z z' := by
  intro hadj
  have hv := zAdjacent_val hadj
  rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;> omega

/-- A horizontal edge together with the z layer on which it lies. -/
def horizontalAt (e : OLEdge Lx Ly Lz) (z : Fin Lz) : Prop :=
  (∃ (x : Fin Lx) (y : Fin Ly), e = olEX x y z) ∨
    (∃ (x : Fin Lx) (y : Fin Ly), e = olEY x y z)

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.horizontalAt_z_unique` with the stated hypotheses. -/
lemma horizontalAt_z_unique {e : OLEdge Lx Ly Lz} {z z' : Fin Lz}
    (h : horizontalAt e z) (h' : horizontalAt e z') : z = z' := by
  rcases h with ⟨x, y, he⟩ | ⟨x, y, he⟩
  · rcases h' with ⟨x', y', he'⟩ | ⟨x', y', he'⟩
    · exact ((olEX_inj).mp (he.symm.trans he')).2.2
    · have hbad := he.symm.trans he'
      simp [olEX, olEY] at hbad
  · rcases h' with ⟨x', y', he'⟩ | ⟨x', y', he'⟩
    · have hbad := he.symm.trans he'
      simp [olEY, olEX] at hbad
    · exact ((olEY_inj).mp (he.symm.trans he')).2.2

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.horizontalAt_z_eq_of_cofacial_boundary` with the stated hypotheses. -/
lemma horizontalAt_z_eq_of_cofacial_boundary (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 3 ≤ Lz) {e e' : OLEdge Lx Ly Lz} {z z' : Fin Lz}
    (he : horizontalAt e z) (he' : horizontalAt e' z')
    (hbz : boundaryZ (Lz:=Lz) z) (hbz' : boundaryZ (Lz:=Lz) z')
    (hcof : cofacial e e') : z = z' := by
  rcases he with ⟨x, y, he⟩ | ⟨x, y, he⟩ <;>
    rcases he' with ⟨x', y', he'⟩ | ⟨x', y', he'⟩
  · subst e; subst e'
    have hf := cofacial_EX_EX_general_forward hLy x x' y y' z z' hcof
    rcases hf.2 with ⟨hz, _⟩ | ⟨_, hadj⟩
    · exact hz
    · exact False.elim (not_zAdjacent_boundary hLz hbz hbz' hadj)
  · subst e; subst e'
    exact (cofacial_EX_EY_general_forward hLy x x' y y' z z' hcof).1
  · subst e; subst e'
    have hcof' : cofacial (olEX x' y' z') (olEY x y z) :=
      (cofacial_comm).mp hcof
    exact ((cofacial_EX_EY_general_forward hLy x' x y' y z' z hcof').1).symm
  · subst e; subst e'
    have hf := cofacial_EY_EY_general_forward hLx x x' y y' z z' hcof
    rcases hf.2 with ⟨hz, _⟩ | ⟨_, hadj⟩
    · exact hz
    · exact False.elim (not_zAdjacent_boundary hLz hbz hbz' hadj)

/-- Each pair of distinct support edges has exactly one common face. -/
lemma weight_four_support_pair_common_face_unique (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4)
    {e e' : OLEdge Lx Ly Lz} (he : e ∈ support v) (he' : e' ∈ support v)
    (hne : e ≠ e') :
    ∃! f : OLFace Lx Ly Lz,
      e ∈ olFaceBoundary f ∧ e' ∈ olFaceBoundary f := by
  have hcof := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
    e e' he he' hne
  let f0 := Classical.choose hcof
  have hf0 : e ∈ olFaceBoundary f0 ∧ e' ∈ olFaceBoundary f0 :=
    Classical.choose_spec hcof
  refine ⟨f0, hf0, ?_⟩
  intro g hg
  by_contra hgf
  have hsub : ({e, e'} : Finset (OLEdge Lx Ly Lz)) ⊆
      olFaceBoundary f0 ∩ olFaceBoundary g := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hf0.1, hg.1⟩
    · exact Finset.mem_inter.mpr ⟨hf0.2, hg.2⟩
  have hcard2 : ({e, e'} : Finset (OLEdge Lx Ly Lz)).card = 2 :=
    Finset.card_pair hne
  have hge2 : 2 ≤ (olFaceBoundary f0 ∩ olFaceBoundary g).card := by
    have := Finset.card_le_card hsub
    simpa [hcard2] using this
  have hle1 := face_inter_bound hLx hLy f0 g (Ne.symm hgf)
  omega

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.not_zAdjacent_zero_last` with the stated hypotheses. -/
lemma not_zAdjacent_zero_last (hLz : 3 ≤ Lz) :
    ¬ zAdjacent (Lz:=Lz) (⟨0, by omega⟩ : Fin Lz) ⟨Lz - 1, by omega⟩ := by
  apply not_zAdjacent_boundary hLz
  · simp [boundaryZ]
  · simp [boundaryZ]

/-- In a weight-four kernel support with `Lz >= 3`, all four horizontal
boundary edges lie on the same boundary z layer. -/
lemma weight_four_support_single_boundary_layer (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 3 ≤ Lz) (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4) :
    ∃ z0 : Fin Lz, boundaryZ (Lz:=Lz) z0 ∧
      ∀ e : OLEdge Lx Ly Lz, e ∈ support v → horizontalAt e z0 := by
  have hLz2 : 2 ≤ Lz := by omega
  have hS : (support v).card = 4 := support_card_eq_weight v hw
  have hpos : 0 < (support v).card := by omega
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
  have hv0 : v e0 ≠ 0 := (Finset.mem_filter.mp he0).2
  have hb0 := weight_four_support_boundary_horizontal hLx hLy hLz2 v hker hw e0 hv0
  rcases hb0 with ⟨x0, y0, z0, hbz0, heq0⟩ |
      ⟨x0, y0, z0, hbz0, heq0⟩
  · have H0 : horizontalAt e0 z0 := Or.inl ⟨x0, y0, heq0⟩
    refine ⟨z0, hbz0, ?_⟩
    intro e he
    have hve : v e ≠ 0 := (Finset.mem_filter.mp he).2
    have hb := weight_four_support_boundary_horizontal hLx hLy hLz2 v hker hw e hve
    rcases hb with ⟨x, y, z, hbz, heq⟩ | ⟨x, y, z, hbz, heq⟩
    · have He : horizontalAt e z := Or.inl ⟨x, y, heq⟩
      by_cases hee : e = e0
      · have He0 : horizontalAt e0 z := by simpa [hee] using He
        have hz : z = z0 := horizontalAt_z_unique He0 H0
        simpa [hee, hz] using He
      · have hcof := weight_four_support_pairwise_cofacial hLx hLy hLz2 v hker hw
          e e0 he he0 hee
        have hz : z = z0 :=
          horizontalAt_z_eq_of_cofacial_boundary hLx hLy hLz He H0 hbz hbz0 hcof
        subst z
        exact He
    · have He : horizontalAt e z := Or.inr ⟨x, y, heq⟩
      by_cases hee : e = e0
      · have He0 : horizontalAt e0 z := by simpa [hee] using He
        have hz : z = z0 := horizontalAt_z_unique He0 H0
        simpa [hee, hz] using He
      · have hcof := weight_four_support_pairwise_cofacial hLx hLy hLz2 v hker hw
          e e0 he he0 hee
        have hz : z = z0 :=
          horizontalAt_z_eq_of_cofacial_boundary hLx hLy hLz He H0 hbz hbz0 hcof
        subst z
        exact He
  · have H0 : horizontalAt e0 z0 := Or.inr ⟨x0, y0, heq0⟩
    refine ⟨z0, hbz0, ?_⟩
    intro e he
    have hve : v e ≠ 0 := (Finset.mem_filter.mp he).2
    have hb := weight_four_support_boundary_horizontal hLx hLy hLz2 v hker hw e hve
    rcases hb with ⟨x, y, z, hbz, heq⟩ | ⟨x, y, z, hbz, heq⟩
    · have He : horizontalAt e z := Or.inl ⟨x, y, heq⟩
      by_cases hee : e = e0
      · have He0 : horizontalAt e0 z := by simpa [hee] using He
        have hz : z = z0 := horizontalAt_z_unique He0 H0
        simpa [hee, hz] using He
      · have hcof := weight_four_support_pairwise_cofacial hLx hLy hLz2 v hker hw
          e e0 he he0 hee
        have hz : z = z0 :=
          horizontalAt_z_eq_of_cofacial_boundary hLx hLy hLz He H0 hbz hbz0 hcof
        subst z
        exact He
    · have He : horizontalAt e z := Or.inr ⟨x, y, heq⟩
      by_cases hee : e = e0
      · have He0 : horizontalAt e0 z := by simpa [hee] using He
        have hz : z = z0 := horizontalAt_z_unique He0 H0
        simpa [hee, hz] using He
      · have hcof := weight_four_support_pairwise_cofacial hLx hLy hLz2 v hker hw
          e e0 he he0 hee
        have hz : z = z0 :=
          horizontalAt_z_eq_of_cofacial_boundary hLx hLy hLz He H0 hbz hbz0 hcof
        subst z
        exact He

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]

/-- Forget the z layer of an edge and place every horizontal edge on layer
`0` of a two-layer slab.  This is only used on horizontal edges. -/
def toTwo (e : OLEdge Lx Ly Lz) : OLEdge Lx Ly 2 :=
  match e with
  | Sum.inl (x, y, _) => olEX x y (0 : Fin 2)
  | Sum.inr (Sum.inl (x, y, _)) => olEY x y (0 : Fin 2)
  | Sum.inr (Sum.inr (x, y, _)) => olEZ x y (0 : Fin (2 - 1))

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.toTwo_EX` with the stated hypotheses. -/
lemma toTwo_EX (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    toTwo (olEX x y z) = olEX x y (0 : Fin 2) := rfl

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.toTwo_EY` with the stated hypotheses. -/
lemma toTwo_EY (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    toTwo (olEY x y z) = olEY x y (0 : Fin 2) := rfl

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.toTwo_EZ` with the stated hypotheses. -/
lemma toTwo_EZ (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    toTwo (olEZ x y i) = olEZ x y (0 : Fin (2 - 1)) := rfl

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.horizontalAt_toTwo` with the stated hypotheses. -/
lemma horizontalAt_toTwo {e : OLEdge Lx Ly Lz} {z : Fin Lz}
    (he : horizontalAt e z) : horizontalAt (toTwo e) (0 : Fin 2) := by
  rcases he with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · exact Or.inl ⟨x, y, toTwo_EX x y z⟩
  · exact Or.inr ⟨x, y, toTwo_EY x y z⟩

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.toTwo_inj_on` with the stated hypotheses. -/
lemma toTwo_inj_on {e e' : OLEdge Lx Ly Lz} {z : Fin Lz}
    (he : horizontalAt e z) (he' : horizontalAt e' z)
    (h : toTwo e = toTwo e') : e = e' := by
  rcases he with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;>
    rcases he' with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩
  · have h' : olEX x y (0 : Fin 2) = olEX x' y' (0 : Fin 2) := by
      simpa [toTwo_EX] using h
    obtain ⟨hx, hy, _⟩ := (olEX_inj).mp h'
    simp [hx, hy]
  · have h' : olEX x y (0 : Fin 2) = olEY x' y' (0 : Fin 2) := by
      simpa [toTwo_EX, toTwo_EY] using h
    simp [olEX, olEY] at h'
  · have h' : olEY x y (0 : Fin 2) = olEX x' y' (0 : Fin 2) := by
      simpa [toTwo_EX, toTwo_EY] using h
    simp [olEX, olEY] at h'
  · have h' : olEY x y (0 : Fin 2) = olEY x' y' (0 : Fin 2) := by
      simpa [toTwo_EY] using h
    obtain ⟨hx, hy, _⟩ := (olEY_inj).mp h'
    simp [hx, hy]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.toTwo_mem_FXY_iff` with the stated hypotheses. -/
lemma toTwo_mem_FXY_iff {e : OLEdge Lx Ly Lz} {z : Fin Lz}
    (he : horizontalAt e z) (u : Fin Lx) (v : Fin Ly) :
    toTwo e ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) ↔
      e ∈ olFaceBoundary (olFXY u v z) := by
  rcases he with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · rw [toTwo_EX, EX_mem_FXY_general (Lx:=Lx) (Ly:=Ly) (Lz:=2) x u y v 0 0,
      EX_mem_FXY_general (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x u y v z z]
    simp
  · rw [toTwo_EY, EY_mem_FXY_general (Lx:=Lx) (Ly:=Ly) (Lz:=2) x u y v 0 0,
      EY_mem_FXY_general (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x u y v z z]
    simp

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Cofaciality of horizontal edges at one z layer is preserved by the
forgetful map to a two-layer slab. -/
lemma cofacial_toTwo_of_horizontalAt (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    {e e' : OLEdge Lx Ly Lz} {z : Fin Lz}
    (he : horizontalAt e z) (he' : horizontalAt e' z)
    (hc : cofacial e e') : cofacial (toTwo e) (toTwo e') := by
  rcases he with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;>
    rcases he' with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩
  · have hf := cofacial_EX_EX_general_forward hLy x x' y y' z z hc
    refine (SlabWeightFourGeneral.cofacial_EX_EX x x' y y' 0 0).mpr
      ⟨hf.1, ?_⟩
    rcases hf.2 with ⟨_, hyrel⟩ | ⟨hy, _⟩
    · rcases hyrel with hy | hy | hy
      · exact Or.inl hy.symm
      · exact Or.inr ⟨rfl, Or.inr (by
          rw [hy]
          exact (olNextY_prevY (Ly:=Ly) hLy y).symm)⟩
      · exact Or.inr ⟨rfl, Or.inl hy⟩
    · exact Or.inl hy
  · have hf := cofacial_EX_EY_general_forward hLy x x' y y' z z hc
    exact (SlabWeightFourGeneral.cofacial_EX_EY hLy x x' y y' 0 0).mpr
      ⟨rfl, hf.2.1, hf.2.2⟩
  · have hc' : cofacial (olEX x' y' z) (olEY x y z) := (cofacial_comm).mp hc
    have hf := cofacial_EX_EY_general_forward hLy x' x y' y z z hc'
    have h2 := (SlabWeightFourGeneral.cofacial_EX_EY hLy x' x y' y 0 0).mpr
      ⟨rfl, hf.2.1, hf.2.2⟩
    have h2' : cofacial (olEX x' y' (0 : Fin 2)) (olEY x y (0 : Fin 2)) := h2
    exact (cofacial_comm).mp h2'
  · have hf := cofacial_EY_EY_general_forward hLx x x' y y' z z hc
    refine (SlabWeightFourGeneral.cofacial_EY_EY x x' y y' 0 0).mpr
      ⟨hf.1, ?_⟩
    rcases hf.2 with ⟨_, hxrel⟩ | ⟨hx, _⟩
    · rcases hxrel with hx | hx | hx
      · exact Or.inl hx.symm
      · exact Or.inr ⟨rfl, Or.inr (by
          rw [hx]
          exact (olNextX_prevX (Lx:=Lx) hLx x).symm)⟩
      · exact Or.inr ⟨rfl, Or.inl hx⟩
    · exact Or.inl hx

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly Lz : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.not_horizontalAt_EZ` with the stated hypotheses. -/
lemma not_horizontalAt_EZ (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1))
    {z : Fin Lz} : ¬ horizontalAt (olEZ x y i) z := by
  rintro (⟨x', y', h⟩ | ⟨x', y', h⟩)
  · simp [olEZ, olEX] at h
  · simp [olEZ, olEY] at h

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.horizontalAt_of_mem_FXY` with the stated hypotheses. -/
lemma horizontalAt_of_mem_FXY {e : OLEdge Lx Ly Lz} {u : Fin Lx} {v : Fin Ly}
    {z : Fin Lz} (he : e ∈ olFaceBoundary (olFXY u v z)) :
    horizontalAt e z := by
  rw [mem_olFXY_boundary] at he
  rcases he with h | h | h | h
  · subst e; exact Or.inl ⟨u, v, rfl⟩
  · subst e; exact Or.inr ⟨olNextX (Lx:=Lx) u, v, rfl⟩
  · subst e; exact Or.inl ⟨u, olNextY (Ly:=Ly) v, rfl⟩
  · subst e; exact Or.inr ⟨u, v, rfl⟩

/-- Source contract for `QecReproduction.SlabWeightFourGeneralLz.horizontalAt_exists_layer` with the stated hypotheses. -/
lemma horizontalAt_exists_layer {e : OLEdge Lx Ly 2} {z : Fin 2}
    (h : horizontalAt e z) :
    (∃ (x : Fin Lx) (y : Fin Ly), ∃ z' : Fin 2, e = olEX x y z') ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z' : Fin 2, e = olEY x y z') := by
  rcases h with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · exact Or.inl ⟨x, y, z, rfl⟩
  · exact Or.inr ⟨x, y, z, rfl⟩

/-- Four distinct horizontal edges on one fixed z layer that are pairwise
cofacial are exactly the boundary of one xy face. -/
theorem four_cofacial_same_layer_are_face (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (z : Fin Lz) (e1 e2 e3 e4 : OLEdge Lx Ly Lz)
    (hhor1 : horizontalAt e1 z) (hhor2 : horizontalAt e2 z)
    (hhor3 : horizontalAt e3 z) (hhor4 : horizontalAt e4 z)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne14 : e1 ≠ e4)
    (hne23 : e2 ≠ e3) (hne24 : e2 ≠ e4) (hne34 : e3 ≠ e4)
    (c12 : cofacial e1 e2) (c13 : cofacial e1 e3) (c14 : cofacial e1 e4)
    (c23 : cofacial e2 e3) (c24 : cofacial e2 e4) (c34 : cofacial e3 e4) :
    ∃ (u : Fin Lx) (v : Fin Ly),
      ({e1, e2, e3, e4} : Finset (OLEdge Lx Ly Lz)) =
        olFaceBoundary (olFXY u v z) := by
  let e1' : OLEdge Lx Ly 2 := toTwo e1
  let e2' : OLEdge Lx Ly 2 := toTwo e2
  let e3' : OLEdge Lx Ly 2 := toTwo e3
  let e4' : OLEdge Lx Ly 2 := toTwo e4
  let imageSet : Finset (OLEdge Lx Ly 2) := {e1', e2', e3', e4'}
  have hhor1' : horizontalAt e1' (0 : Fin 2) := by
    simpa [e1'] using horizontalAt_toTwo hhor1
  have hhor2' : horizontalAt e2' (0 : Fin 2) := by
    simpa [e2'] using horizontalAt_toTwo hhor2
  have hhor3' : horizontalAt e3' (0 : Fin 2) := by
    simpa [e3'] using horizontalAt_toTwo hhor3
  have hhor4' : horizontalAt e4' (0 : Fin 2) := by
    simpa [e4'] using horizontalAt_toTwo hhor4
  have hne12' : e1' ≠ e2' := by
    intro h
    exact hne12 (toTwo_inj_on hhor1 hhor2 (by simpa [e1', e2'] using h))
  have hne13' : e1' ≠ e3' := by
    intro h
    exact hne13 (toTwo_inj_on hhor1 hhor3 (by simpa [e1', e3'] using h))
  have hne14' : e1' ≠ e4' := by
    intro h
    exact hne14 (toTwo_inj_on hhor1 hhor4 (by simpa [e1', e4'] using h))
  have hne23' : e2' ≠ e3' := by
    intro h
    exact hne23 (toTwo_inj_on hhor2 hhor3 (by simpa [e2', e3'] using h))
  have hne24' : e2' ≠ e4' := by
    intro h
    exact hne24 (toTwo_inj_on hhor2 hhor4 (by simpa [e2', e4'] using h))
  have hne34' : e3' ≠ e4' := by
    intro h
    exact hne34 (toTwo_inj_on hhor3 hhor4 (by simpa [e3', e4'] using h))
  have c12' : cofacial e1' e2' := by
    simpa [e1', e2'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor1 hhor2 c12
  have c13' : cofacial e1' e3' := by
    simpa [e1', e3'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor1 hhor3 c13
  have c14' : cofacial e1' e4' := by
    simpa [e1', e4'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor1 hhor4 c14
  have c23' : cofacial e2' e3' := by
    simpa [e2', e3'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor2 hhor3 c23
  have c24' : cofacial e2' e4' := by
    simpa [e2', e4'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor2 hhor4 c24
  have c34' : cofacial e3' e4' := by
    simpa [e3', e4'] using cofacial_toTwo_of_horizontalAt hLx hLy hhor3 hhor4 c34
  have hhor1T := horizontalAt_exists_layer hhor1'
  have hhor2T := horizontalAt_exists_layer hhor2'
  have hhor3T := horizontalAt_exists_layer hhor3'
  have hhor4T := horizontalAt_exists_layer hhor4'
  obtain ⟨f2, hf2⟩ :=
    SlabWeightFourGeneral.four_pairwise_cofacial_are_face hLx hLy
      e1' e2' e3' e4' hne12' hne13' hne14' hne23' hne24' hne34'
      hhor1T hhor2T hhor3T hhor4T c12' c13' c14' c23' c24' c34'
  have hhorImage : ∀ e' ∈ imageSet, horizontalAt e' (0 : Fin 2) := by
    intro e' he'
    simp only [imageSet, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · exact hhor1'
    · exact hhor2'
    · exact hhor3'
    · exact hhor4'
  have hf2FXY : ∃ (u : Fin Lx) (v : Fin Ly), f2 = olFXY u v (0 : Fin 2) := by
    rcases f2 with ⟨u, v, z2⟩ | ⟨u, v, i2⟩ | ⟨u, v, i2⟩
    · have hf2Image : imageSet = olFaceBoundary (olFXY u v z2) := by
        simpa only [imageSet, olFXY] using hf2
      have hz2 : z2 = 0 := by
        have hb : olEX u v z2 ∈ olFaceBoundary (olFXY u v z2) :=
          olEX_mem_olFXY u v z2
        have himg : olEX u v z2 ∈ imageSet := by
          rw [hf2Image]
          exact hb
        have hh : horizontalAt (olEX u v z2) (0 : Fin 2) :=
          hhorImage _ himg
        exact horizontalAt_z_unique (Or.inl ⟨u, v, rfl⟩) hh
      exact ⟨u, v, by rw [hz2]; rfl⟩
    · exfalso
      have hf2Image : imageSet = olFaceBoundary (olFXZ u v i2) := by
        simpa only [imageSet, olFXZ] using hf2
      have hb : olEZ u v i2 ∈ olFaceBoundary (olFXZ u v i2) := by
        simp [olFXZ, olFaceBoundary]
      have himg : olEZ u v i2 ∈ imageSet := by
        rw [hf2Image]
        exact hb
      exact not_horizontalAt_EZ u v i2 (hhorImage _ himg)
    · exfalso
      have hf2Image : imageSet = olFaceBoundary (olFYZ u v i2) := by
        simpa only [imageSet, olFYZ] using hf2
      have hb : olEZ u v i2 ∈ olFaceBoundary (olFYZ u v i2) := by
        simp [olFYZ, olFaceBoundary]
      have himg : olEZ u v i2 ∈ imageSet := by
        rw [hf2Image]
        exact hb
      exact not_horizontalAt_EZ u v i2 (hhorImage _ himg)
  obtain ⟨u, v, hf2eq⟩ := hf2FXY
  have hf2' : imageSet = olFaceBoundary (olFXY u v (0 : Fin 2)) := by
    simpa [hf2eq] using hf2
  refine ⟨u, v, ?_⟩
  ext e
  constructor
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have himg : e1' ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) := by
        rw [← hf2']
        simp [imageSet]
      exact (toTwo_mem_FXY_iff hhor1 u v).mp (by simpa [e1'] using himg)
    · have himg : e2' ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) := by
        rw [← hf2']
        simp [imageSet]
      exact (toTwo_mem_FXY_iff hhor2 u v).mp (by simpa [e2'] using himg)
    · have himg : e3' ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) := by
        rw [← hf2']
        simp [imageSet]
      exact (toTwo_mem_FXY_iff hhor3 u v).mp (by simpa [e3'] using himg)
    · have himg : e4' ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) := by
        rw [← hf2']
        simp [imageSet]
      exact (toTwo_mem_FXY_iff hhor4 u v).mp (by simpa [e4'] using himg)
  · intro he
    have hhorE : horizontalAt e z := horizontalAt_of_mem_FXY he
    have hto : toTwo e ∈ olFaceBoundary (olFXY u v (0 : Fin 2)) :=
      (toTwo_mem_FXY_iff hhorE u v).mpr he
    have himg : toTwo e ∈ imageSet := by
      rw [hf2']
      exact hto
    simp only [Finset.mem_insert, Finset.mem_singleton]
    simp only [imageSet, Finset.mem_insert, Finset.mem_singleton] at himg
    rcases himg with h | h | h | h
    · left
      exact toTwo_inj_on hhorE hhor1 (by simpa [e1'] using h)
    · right; left
      exact toTwo_inj_on hhorE hhor2 (by simpa [e2'] using h)
    · right; right; left
      exact toTwo_inj_on hhorE hhor3 (by simpa [e3'] using h)
    · right; right; right
      exact toTwo_inj_on hhorE hhor4 (by simpa [e4'] using h)

end SlabWeightFourGeneralLz
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneralLz
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- There is no weight-four kernel vector for arbitrary `Lz >= 2`. -/
theorem no_weight_four_ker_general (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) (v : OLEdge Lx Ly Lz → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0) :
    olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v ≠ 4 := by
  intro hw
  by_cases hLz2 : Lz = 2
  · subst Lz
    exact SlabWeightFourGeneral.no_weight_four_ker hLx hLy v hker hw
  · have hLz3 : 3 ≤ Lz := by omega
    let S := support v
    have hS : S.card = 4 := by
      simpa [S] using support_card_eq_weight v hw
    obtain ⟨e1, e2, e3, e4, hne12, hne13, hne14, hne23, hne24, hne34, hs⟩ :=
      Finset.card_eq_four.mp hS
    have hs' : support v = {e1, e2, e3, e4} := by simpa [S] using hs
    have he1 : e1 ∈ S := by rw [hs]; simp
    have he2 : e2 ∈ S := by rw [hs]; simp
    have he3 : e3 ∈ S := by rw [hs]; simp
    have he4 : e4 ∈ S := by rw [hs]; simp
    have hsingle := weight_four_support_single_boundary_layer hLx hLy hLz3 v hker hw
    obtain ⟨z0, _hbz0, hhor⟩ := hsingle
    have hhor1 : horizontalAt e1 z0 := hhor e1 (by simpa [S] using he1)
    have hhor2 : horizontalAt e2 z0 := hhor e2 (by simpa [S] using he2)
    have hhor3 : horizontalAt e3 z0 := hhor e3 (by simpa [S] using he3)
    have hhor4 : horizontalAt e4 z0 := hhor e4 (by simpa [S] using he4)
    have c12 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e1 e2 (by simpa [S] using he1) (by simpa [S] using he2) hne12
    have c13 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e1 e3 (by simpa [S] using he1) (by simpa [S] using he3) hne13
    have c14 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e1 e4 (by simpa [S] using he1) (by simpa [S] using he4) hne14
    have c23 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e2 e3 (by simpa [S] using he2) (by simpa [S] using he3) hne23
    have c24 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e2 e4 (by simpa [S] using he2) (by simpa [S] using he4) hne24
    have c34 := weight_four_support_pairwise_cofacial hLx hLy hLz v hker hw
      e3 e4 (by simpa [S] using he3) (by simpa [S] using he4) hne34
    obtain ⟨u, v0, hface⟩ := four_cofacial_same_layer_are_face hLx hLy z0
      e1 e2 e3 e4 hhor1 hhor2 hhor3 hhor4
      hne12 hne13 hne14 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34
    have hsupp : support v = olFaceBoundary (olFXY u v0 z0) := by
      rw [hs', hface]
    have hfilter : (support v).filter (fun e => olFXY u v0 z0 ∈ faceSet e) = support v := by
      ext e
      constructor
      · intro h
        exact (Finset.mem_filter.mp h).1
      · intro he
        refine Finset.mem_filter.mpr ⟨he, ?_⟩
        have hb : e ∈ olFaceBoundary (olFXY u v0 z0) := by
          simpa [hsupp] using he
        exact (mem_faceSet).mpr hb
    exact no_face_four hLx hLy hLz v hker (support_card_eq_weight v hw)
      (olFXY u v0 z0) (by rw [hfilter, support_card_eq_weight v hw])

/-- General `Lz >= 2` X-distance lower bound five for the open-boundary slab. -/
theorem slab_dX_ge_five_general (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) {v : OLEdge Lx Ly Lz → ZMod 2}
    (hne : v ≠ 0)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (Matrix.transpose (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))))) :
    5 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v := by
  have h4 := SlabXDistantFour.slab_x_distance_lower_bound_four
    (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hLz hne hker hnot
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v ≤ 4 := by omega
  have hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 4 := by omega
  exact no_weight_four_ker_general hLx hLy hLz v hker hw

end SlabWeightFourGeneralLz
end QecReproduction
