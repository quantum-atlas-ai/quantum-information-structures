module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
/-
# Weight-four structure for `Lz = 2` slabs of arbitrary width

The earlier `SlabWeightFourStructural.lean` file treats the fixed `3 x 3 x 2`
slab.  This file parameterizes the reusable incidence part to arbitrary
`Lx, Ly >= 3` with `Lz = 2`.

The direction correction is important: for `Lz >= 3`, a horizontal edge in the
interior z layer can lie in four faces (two `xy` faces and two `xz`/`yz`
faces), so the fixed-slab statement "degree three iff horizontal" does not
generalize to all `Lz >= 2`.  It does generalize to `Lz = 2`: every `x`/`y`
edge then lies in exactly three faces, while a `z` edge lies in four faces.
The open direction is a separate `Lz >= 3` degree-four problem.

This file proves:

* `faceSet_card_eq_three_iff_horizontal`: for `Lz = 2`, an edge lies in
  exactly three faces iff it is an `x` or `y` edge;
* `cofacial_EX_EX`, `cofacial_EY_EY`, `cofacial_EX_EY`: the exact coordinate
  criteria for two horizontal edges to share a face, parameterized by
  `Lx, Ly >= 3`;
* `four_pairwise_cofacial_are_face`: four pairwise-cofacial horizontal edges
  are one `xy` face boundary;
* `no_weight_four_ker` and `slab_lz2_dX_ge_five`: the general `Lz = 2`
  weight-four exclusion and the `dX >= 5` lower bound, for `Lx, Ly >= 3`
  and the existing logical subspace condition.

For `Lz >= 3`, horizontal edges in an interior z layer have four incident
faces; that degree-four regime is a separate open direction and is not covered
by this file.
-/

public import QuantumInformationStructures.QecReproduction.SlabFaceIntersection
public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction
public import QuantumInformationStructures.QecReproduction.SlabXDistantFour

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace QecReproduction
namespace SlabWeightFourGeneral

open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

abbrev E := OLEdge Lx Ly 2
abbrev F := OLFace Lx Ly 2

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.olZInterval2_unique` with the stated hypotheses. -/
lemma olZInterval2_unique (i : Fin (2 - 1)) (z : Fin 2) :
    i = olZInterval (Lz:=2) (by decide) z := by
  apply Fin.ext
  have hi : i.val < 2 - 1 := i.isLt
  have hj : (olZInterval (Lz:=2) (by decide) z).val < 2 - 1 :=
    (olZInterval (Lz:=2) (by decide) z).isLt
  omega

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_EX_subset` with the stated hypotheses. -/
lemma faceSet_EX_subset (hLy : 3 ≤ Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    ∀ f : F, f ∈ faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEX x y z) →
      f = olFXY x y z ∨
      f = olFXY x (olPrevY (Ly:=Ly) y) z ∨
      f = olFXZ x y (olZInterval (Lz:=2) (by decide) z) := by
  intro f hf
  rw [mem_faceSet] at hf
  rcases f with ⟨x', y', z'⟩ | ⟨x', y', i'⟩ | ⟨x', y', i'⟩
  · change olEX x y z ∈ olFaceBoundary (olFXY x' y' z') at hf
    rw [mem_olFXY_boundary] at hf
    rcases hf with h | h | h | h
    · have hc := (olEX_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      left
      simp [olFXY, ← hx, ← hy, ← hz]
    · simp [olEX, olEY] at h
    · have hc := (olEX_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; left
      have hy' : y' = olPrevY (Ly:=Ly) y := by
        have hp := congrArg (olPrevY (Ly:=Ly)) hy
        simpa [olPrevY_nextY (Ly:=Ly) hLy y'] using hp.symm
      simp [olFXY, ← hx, ← hz, hy']
    · simp [olEX, olEY] at h
  · change olEX x y z ∈ olFaceBoundary (olFXZ x' y' i') at hf
    rw [mem_olFXZ_boundary] at hf
    rcases hf with h | h | h | h
    · have hc := (olEX_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; right
      have hi : i' = olZInterval (Lz:=2) (by decide) z := olZInterval2_unique i' z
      simp [olFXZ, ← hx, ← hy, hi]
    · simp [olEX, olEZ] at h
    · have hc := (olEX_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; right
      have hi : i' = olZInterval (Lz:=2) (by decide) z := olZInterval2_unique i' z
      simp [olFXZ, ← hx, ← hy, hi]
    · simp [olEX, olEZ] at h
  · change olEX x y z ∈ olFaceBoundary (olFYZ x' y' i') at hf
    rw [mem_olFYZ_boundary] at hf
    simp [olEX, olEY, olEZ] at hf

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_EX_card` with the stated hypotheses. -/
lemma faceSet_EX_card (hLy : 3 ≤ Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEX x y z)).card = 3 := by
  let f1 : F := olFXY x y z
  let f2 : F := olFXY x (olPrevY (Ly:=Ly) y) z
  let f3 : F := olFXZ x y (olZInterval (Lz:=2) (by decide) z)
  have hsub3 : ({f1, f2, f3} : Finset F) ⊆ faceSet (olEX x y z) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact mem_faceSet.mpr (olEX_mem_olFXY x y z)
    · exact mem_faceSet.mpr (by
        simp [f2, olFXY, olFaceBoundary, olEX, olNextY_prevY (Ly:=Ly) hLy y])
    · exact mem_faceSet.mpr (olEX_mem_olFXZ_interval (Lz:=2) (by decide) x y z)
  have h12 : f1 ≠ f2 := by
    intro h
    simp [f1, f2, olFXY] at h
    exact olPrevY_ne (Ly:=Ly) hLy y h.symm
  have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFXZ]
  have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFXZ]
  have hcard3 : ({f1, f2, f3} : Finset F).card = 3 := by simp [h12, h13, h23]
  have hge : 3 ≤ (faceSet (olEX x y z)).card := by
    simpa [hcard3] using Finset.card_le_card hsub3
  have hsub : faceSet (olEX x y z) ⊆ ({f1, f2, f3} : Finset F) := by
    intro f hf
    simpa [f1, f2, f3] using faceSet_EX_subset hLy x y z f hf
  have hle : (faceSet (olEX x y z)).card ≤ ({f1, f2, f3} : Finset F).card :=
    Finset.card_le_card hsub
  have hle3 : ({f1, f2, f3} : Finset F).card ≤ 3 := Finset.card_le_three
  omega

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_EY_subset` with the stated hypotheses. -/
lemma faceSet_EY_subset (hLx : 3 ≤ Lx) (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    ∀ f : F, f ∈ faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEY x y z) →
      f = olFXY x y z ∨
      f = olFXY (olPrevX (Lx:=Lx) x) y z ∨
      f = olFYZ x y (olZInterval (Lz:=2) (by decide) z) := by
  intro f hf
  rw [mem_faceSet] at hf
  rcases f with ⟨x', y', z'⟩ | ⟨x', y', i'⟩ | ⟨x', y', i'⟩
  · change olEY x y z ∈ olFaceBoundary (olFXY x' y' z') at hf
    rw [mem_olFXY_boundary] at hf
    rcases hf with h | h | h | h
    · simp [olEY, olEX] at h
    · have hc := (olEY_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; left
      have hx' : x' = olPrevX (Lx:=Lx) x := by
        have hp := congrArg (olPrevX (Lx:=Lx)) hx
        simpa [olPrevX_nextX (Lx:=Lx) hLx x'] using hp.symm
      simp [olFXY, ← hy, ← hz, hx']
    · simp [olEY, olEX] at h
    · have hc := (olEY_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      left
      simp [olFXY, ← hx, ← hy, ← hz]
  · change olEY x y z ∈ olFaceBoundary (olFXZ x' y' i') at hf
    rw [mem_olFXZ_boundary] at hf
    simp [olEY, olEX, olEZ] at hf
  · change olEY x y z ∈ olFaceBoundary (olFYZ x' y' i') at hf
    rw [mem_olFYZ_boundary] at hf
    rcases hf with h | h | h | h
    · have hc := (olEY_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; right
      have hi : i' = olZInterval (Lz:=2) (by decide) z := olZInterval2_unique i' z
      simp [olFYZ, ← hx, ← hy, hi]
    · simp [olEY, olEZ] at h
    · have hc := (olEY_inj).mp h
      rcases hc with ⟨hx, hy, hz⟩
      right; right
      have hi : i' = olZInterval (Lz:=2) (by decide) z := olZInterval2_unique i' z
      simp [olFYZ, ← hx, ← hy, hi]
    · simp [olEY, olEZ] at h

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_EY_card` with the stated hypotheses. -/
lemma faceSet_EY_card (hLx : 3 ≤ Lx) (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEY x y z)).card = 3 := by
  let f1 : F := olFXY x y z
  let f2 : F := olFXY (olPrevX (Lx:=Lx) x) y z
  let f3 : F := olFYZ x y (olZInterval (Lz:=2) (by decide) z)
  have hsub3 : ({f1, f2, f3} : Finset F) ⊆ faceSet (olEY x y z) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact mem_faceSet.mpr (by simp [f1, olFXY, olFaceBoundary, olEY])
    · exact mem_faceSet.mpr (by
        simpa [f2] using olEY_mem_olFXY_prev (Lx:=Lx) hLx x y z)
    · exact mem_faceSet.mpr (olEY_mem_olFYZ_interval (Lz:=2) (by decide) x y z)
  have h12 : f1 ≠ f2 := by
    intro h
    simp [f1, f2, olFXY] at h
    exact olPrevX_ne (Lx:=Lx) hLx x h.symm
  have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFYZ]
  have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFYZ]
  have hcard3 : ({f1, f2, f3} : Finset F).card = 3 := by simp [h12, h13, h23]
  have hge : 3 ≤ (faceSet (olEY x y z)).card := by
    simpa [hcard3] using Finset.card_le_card hsub3
  have hsub : faceSet (olEY x y z) ⊆ ({f1, f2, f3} : Finset F) := by
    intro f hf
    simpa [f1, f2, f3] using faceSet_EY_subset hLx x y z f hf
  have hle : (faceSet (olEY x y z)).card ≤ ({f1, f2, f3} : Finset F).card :=
    Finset.card_le_card hsub
  have hle3 : ({f1, f2, f3} : Finset F).card ≤ 3 := Finset.card_le_three
  omega

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_EZ_card_ge_four` with the stated hypotheses. -/
lemma faceSet_EZ_card_ge_four (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (2 - 1)) :
    4 ≤ (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card := by
  let f1 : F := olFXZ x y i
  let f2 : F := olFXZ (olPrevX (Lx:=Lx) x) y i
  let f3 : F := olFYZ x y i
  let f4 : F := olFYZ x (olPrevY (Ly:=Ly) y) i
  have hsub4 : ({f1, f2, f3, f4} : Finset F) ⊆ faceSet (olEZ x y i) := by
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
  have hcard4 : ({f1, f2, f3, f4} : Finset F).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have := Finset.card_le_card hsub4
  simpa [hcard4] using this

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceSet_card_eq_three_iff_horizontal` with the stated hypotheses. -/
theorem faceSet_card_eq_three_iff_horizontal (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (e : E) :
    (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card = 3 ↔
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e = olEY x y z) := by
  constructor
  · intro hcard
    rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
    · left
      exact ⟨x, y, z, rfl⟩
    · right
      exact ⟨x, y, z, rfl⟩
    · exfalso
      have h4 := faceSet_EZ_card_ge_four (Lx:=Lx) (Ly:=Ly) hLx hLy x y i
      have h3eq : (faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card = 3 := by
        simpa [olEZ] using hcard
      omega
  · rintro (⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩)
    · exact faceSet_EX_card hLy x y z
    · exact faceSet_EY_card hLx x y z

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

def cofacial (e e' : OLEdge Lx Ly 2) : Prop :=
  ∃ f : OLFace Lx Ly 2, e ∈ olFaceBoundary f ∧ e' ∈ olFaceBoundary f

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.EX_mem_FXY_iff` with the stated hypotheses. -/
lemma EX_mem_FXY_iff (x x0 : Fin Lx) (y y0 : Fin Ly) (z z0 : Fin 2) :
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
    · left
      simp [olEX, hx, hz, hy]
    · right; right
      simp [olEX, hx, hz, hy]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.EY_mem_FXY_iff` with the stated hypotheses. -/
lemma EY_mem_FXY_iff (x x0 : Fin Lx) (y y0 : Fin Ly) (z z0 : Fin 2) :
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
    · right; right
      simp [olEY, hx, hy, hz]
    · right; left
      simp [olEY, hx, hy, hz]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.EX_mem_FXZ_iff` with the stated hypotheses. -/
lemma EX_mem_FXZ_iff (x x0 : Fin Lx) (y y0 : Fin Ly) (z : Fin 2)
    (i : Fin (2 - 1)) :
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
    · left
      simp [olEX, hx, hy, hz]
    · right; right
      simp [olEX, hx, hy, hz]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.EY_mem_FYZ_iff` with the stated hypotheses. -/
lemma EY_mem_FYZ_iff (x x0 : Fin Lx) (y y0 : Fin Ly) (z : Fin 2)
    (i : Fin (2 - 1)) :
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
    · left
      simp [olEY, hx, hy, hz]
    · right; right
      simp [olEY, hx, hy, hz]

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.cofacial_EX_EX` with the stated hypotheses. -/
lemma cofacial_EX_EX (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin 2) :
    cofacial (olEX x y z) (olEX x' y' z') ↔
      x = x' ∧ (y = y' ∨
        (z = z' ∧ (y' = olNextY (Ly:=Ly) y ∨ y = olNextY (Ly:=Ly) y'))) := by
  constructor
  · rintro ⟨f, h1, h2⟩
    rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
    · change olEX x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
      change olEX x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
      obtain ⟨hx1, hz1, hy1⟩ := (EX_mem_FXY_iff x x0 y y0 z z0).mp h1
      obtain ⟨hx2, hz2, hy2⟩ := (EX_mem_FXY_iff x' x0 y' y0 z' z0).mp h2
      refine ⟨hx1.trans hx2.symm, ?_⟩
      rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hz1.trans hz2.symm, Or.inl rfl⟩
      · exact Or.inr ⟨hz1.trans hz2.symm, Or.inr rfl⟩
      · exact Or.inl rfl
    · change olEX x y z ∈ olFaceBoundary (olFXZ x0 y0 i0) at h1
      change olEX x' y' z' ∈ olFaceBoundary (olFXZ x0 y0 i0) at h2
      obtain ⟨hx1, hy1, _⟩ := (EX_mem_FXZ_iff x x0 y y0 z i0).mp h1
      obtain ⟨hx2, hy2, _⟩ := (EX_mem_FXZ_iff x' x0 y' y0 z' i0).mp h2
      exact ⟨hx1.trans hx2.symm, Or.inl (hy1.trans hy2.symm)⟩
    · exfalso
      change olEX x y z ∈ olFaceBoundary (olFYZ x0 y0 i0) at h1
      rw [mem_olFYZ_boundary] at h1
      simp [olEX, olEY, olEZ] at h1
  · rintro ⟨hx, hy | ⟨hz, hy' | hy⟩⟩
    · refine ⟨olFXZ x y (olZInterval (Lz:=2) (by decide) z), ?_, ?_⟩
      · exact olEX_mem_olFXZ_interval (Lz:=2) (by decide) x y z
      · have hzi : olZInterval (Lz:=2) (by decide) z =
            olZInterval (Lz:=2) (by decide) z' := olZInterval2_unique _ _
        simpa [← hx, ← hy, ← hzi] using
          (olEX_mem_olFXZ_interval (Lz:=2) (by decide) x' y' z')
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact olEX_mem_olFXY x y z
      · have he : olEX x' y' z' = olEX x (olNextY (Ly:=Ly) y) z := by
          rw [← hx, hy', ← hz]
        rw [he]
        simp [olFXY, olFaceBoundary, olEX]
    · refine ⟨olFXY x y' z, ?_, ?_⟩
      · have he : olEX x y z = olEX x (olNextY (Ly:=Ly) y') z := by
          rw [hy]
        rw [he]
        simp [olFXY, olFaceBoundary, olEX]
      · have he : olEX x' y' z' = olEX x y' z := by
          rw [← hx, ← hz]
        rw [he]
        simp [olFXY, olFaceBoundary, olEX]

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.cofacial_EY_EY` with the stated hypotheses. -/
lemma cofacial_EY_EY (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin 2) :
    cofacial (olEY x y z) (olEY x' y' z') ↔
      y = y' ∧ (x = x' ∨
        (z = z' ∧ (x' = olNextX (Lx:=Lx) x ∨ x = olNextX (Lx:=Lx) x'))) := by
  constructor
  · rintro ⟨f, h1, h2⟩
    rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
    · change olEY x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
      change olEY x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
      obtain ⟨hy1, hz1, hx1⟩ := (EY_mem_FXY_iff x x0 y y0 z z0).mp h1
      obtain ⟨hy2, hz2, hx2⟩ := (EY_mem_FXY_iff x' x0 y' y0 z' z0).mp h2
      refine ⟨hy1.trans hy2.symm, ?_⟩
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hz1.trans hz2.symm, Or.inl rfl⟩
      · exact Or.inr ⟨hz1.trans hz2.symm, Or.inr rfl⟩
      · exact Or.inl rfl
    · exfalso
      change olEY x y z ∈ olFaceBoundary (olFXZ x0 y0 i0) at h1
      rw [mem_olFXZ_boundary] at h1
      simp [olEY, olEX, olEZ] at h1
    · change olEY x y z ∈ olFaceBoundary (olFYZ x0 y0 i0) at h1
      change olEY x' y' z' ∈ olFaceBoundary (olFYZ x0 y0 i0) at h2
      obtain ⟨hx1, hy1, _⟩ := (EY_mem_FYZ_iff x x0 y y0 z i0).mp h1
      obtain ⟨hx2, hy2, _⟩ := (EY_mem_FYZ_iff x' x0 y' y0 z' i0).mp h2
      exact ⟨hy1.trans hy2.symm, Or.inl (hx1.trans hx2.symm)⟩
  · rintro ⟨hy, hx | ⟨hz, hx' | hx⟩⟩
    · refine ⟨olFYZ x y (olZInterval (Lz:=2) (by decide) z), ?_, ?_⟩
      · exact olEY_mem_olFYZ_interval (Lz:=2) (by decide) x y z
      · have hzi : olZInterval (Lz:=2) (by decide) z =
            olZInterval (Lz:=2) (by decide) z' := olZInterval2_unique _ _
        simpa [← hx, ← hy, ← hzi] using
          (olEY_mem_olFYZ_interval (Lz:=2) (by decide) x' y' z')
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact (EY_mem_FXY_iff x x y y z z).mpr ⟨rfl, rfl, Or.inl rfl⟩
      · have he : olEY x' y' z' = olEY (olNextX (Lx:=Lx) x) y z := by
          rw [← hx', ← hy, ← hz]
        rw [he]
        simp [olFXY, olFaceBoundary, olEY]
    · refine ⟨olFXY x' y z, ?_, ?_⟩
      · have he : olEY x y z = olEY (olNextX (Lx:=Lx) x') y z := by
          rw [hx]
        rw [he]
        simp [olFXY, olFaceBoundary, olEY]
      · have he : olEY x' y' z' = olEY x' y z := by
          rw [← hy, ← hz]
        rw [he]
        exact (EY_mem_FXY_iff x' x' y y z z).mpr ⟨rfl, rfl, Or.inl rfl⟩

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.cofacial_EX_EY` with the stated hypotheses. -/
lemma cofacial_EX_EY (hLy : 3 ≤ Ly)
    (x x' : Fin Lx) (y y' : Fin Ly) (z z' : Fin 2) :
    cofacial (olEX x y z) (olEY x' y' z') ↔
      z = z' ∧ (y' = y ∨ y' = olPrevY (Ly:=Ly) y) ∧
        (x' = x ∨ x' = olNextX (Lx:=Lx) x) := by
  constructor
  · rintro ⟨f, h1, h2⟩
    rcases f with ⟨x0, y0, z0⟩ | ⟨x0, y0, i0⟩ | ⟨x0, y0, i0⟩
    · change olEX x y z ∈ olFaceBoundary (olFXY x0 y0 z0) at h1
      change olEY x' y' z' ∈ olFaceBoundary (olFXY x0 y0 z0) at h2
      obtain ⟨hx, hz, hy⟩ := (EX_mem_FXY_iff x x0 y y0 z z0).mp h1
      obtain ⟨hy', hz', hx'⟩ := (EY_mem_FXY_iff x' x0 y' y0 z' z0).mp h2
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
  · rintro ⟨hz, hy, hx⟩
    rcases hy with hy | hy <;> rcases hx with hx | hx
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact olEX_mem_olFXY x y z
      · have he : olEY x' y' z' = olEY x' y z := by rw [hy, ← hz]
        rw [he]
        subst x'
        exact (EY_mem_FXY_iff x x y y z z).mpr ⟨rfl, rfl, Or.inl rfl⟩
    · refine ⟨olFXY x y z, ?_, ?_⟩
      · exact olEX_mem_olFXY x y z
      · have he : olEY x' y' z' = olEY x' y z := by rw [hy, ← hz]
        rw [he]
        subst x'
        exact (EY_mem_FXY_iff (olNextX (Lx:=Lx) x) x y y z z).mpr
          ⟨rfl, rfl, Or.inr rfl⟩
    · refine ⟨olFXY x (olPrevY (Ly:=Ly) y) z, ?_, ?_⟩
      · have he : olEX x y z = olEX x (olNextY (Ly:=Ly) (olPrevY (Ly:=Ly) y)) z := by
          rw [olNextY_prevY (Ly:=Ly) hLy y]
        rw [he]
        simp [olFXY, olFaceBoundary, olEX]
      · have he : olEY x' y' z' = olEY x' (olPrevY (Ly:=Ly) y) z := by rw [hy, ← hz]
        rw [he]
        subst x'
        exact (EY_mem_FXY_iff x x (olPrevY (Ly:=Ly) y) (olPrevY (Ly:=Ly) y) z z).mpr
          ⟨rfl, rfl, Or.inl rfl⟩
    · refine ⟨olFXY x (olPrevY (Ly:=Ly) y) z, ?_, ?_⟩
      · have he : olEX x y z = olEX x (olNextY (Ly:=Ly) (olPrevY (Ly:=Ly) y)) z := by
          rw [olNextY_prevY (Ly:=Ly) hLy y]
        rw [he]
        simp [olFXY, olFaceBoundary, olEX]
      · have he : olEY x' y' z' = olEY x' (olPrevY (Ly:=Ly) y) z := by rw [hy, ← hz]
        rw [he]
        subst x'
        exact (EY_mem_FXY_iff (olNextX (Lx:=Lx) x) x
          (olPrevY (Ly:=Ly) y) (olPrevY (Ly:=Ly) y) z z).mpr
          ⟨rfl, rfl, Or.inr rfl⟩

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.three_values_from_two_next` with the stated hypotheses. -/
lemma three_values_from_two_next (_hLx : 3 ≤ Lx) (x a1 a2 a3 : Fin Lx)
    (h1 : a1 = x ∨ a1 = olNextX (Lx:=Lx) x)
    (h2 : a2 = x ∨ a2 = olNextX (Lx:=Lx) x)
    (h3 : a3 = x ∨ a3 = olNextX (Lx:=Lx) x)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) : False := by
  have hsub : ({a1, a2, a3} : Finset (Fin Lx)) ⊆
      ({x, olNextX (Lx:=Lx) x} : Finset (Fin Lx)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hcard3 : ({a1, a2, a3} : Finset (Fin Lx)).card = 3 := by
    simp [h12, h13, h23]
  have hle2 : ({a1, a2, a3} : Finset (Fin Lx)).card ≤ 2 := by
    have := Finset.card_le_card hsub
    have h2 : ({x, olNextX (Lx:=Lx) x} : Finset (Fin Lx)).card ≤ 2 :=
      Finset.card_le_two
    omega
  omega

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.three_values_from_two_prev` with the stated hypotheses. -/
lemma three_values_from_two_prev (hLy : 3 ≤ Ly) (y b1 b2 b3 : Fin Ly)
    (h1 : y = b1 ∨ y = olPrevY (Ly:=Ly) b1)
    (h2 : y = b2 ∨ y = olPrevY (Ly:=Ly) b2)
    (h3 : y = b3 ∨ y = olPrevY (Ly:=Ly) b3)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) : False := by
  have hb1 : b1 = y ∨ b1 = olNextY (Ly:=Ly) y := by
    rcases h1 with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        b1 = olNextY (olPrevY (Ly:=Ly) b1) := (olNextY_prevY (Ly:=Ly) hLy b1).symm
        _ = olNextY (Ly:=Ly) y := by rw [← h]
  have hb2 : b2 = y ∨ b2 = olNextY (Ly:=Ly) y := by
    rcases h2 with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        b2 = olNextY (olPrevY (Ly:=Ly) b2) := (olNextY_prevY (Ly:=Ly) hLy b2).symm
        _ = olNextY (Ly:=Ly) y := by rw [← h]
  have hb3 : b3 = y ∨ b3 = olNextY (Ly:=Ly) y := by
    rcases h3 with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        b3 = olNextY (olPrevY (Ly:=Ly) b3) := (olNextY_prevY (Ly:=Ly) hLy b3).symm
        _ = olNextY (Ly:=Ly) y := by rw [← h]
  have hsub : ({b1, b2, b3} : Finset (Fin Ly)) ⊆
      ({y, olNextY (Ly:=Ly) y} : Finset (Fin Ly)) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
    rcases hb with rfl | rfl | rfl
    · exact hb1
    · exact hb2
    · exact hb3
  have hcard3 : ({b1, b2, b3} : Finset (Fin Ly)).card = 3 := by
    simp [h12, h13, h23]
  have hle2 : ({b1, b2, b3} : Finset (Fin Ly)).card ≤ 2 := by
    have := Finset.card_le_card hsub
    have h2 : ({y, olNextY (Ly:=Ly) y} : Finset (Fin Ly)).card ≤ 2 :=
      Finset.card_le_two
    omega
  omega

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_one_EX_three_EY_edges` with the stated hypotheses. -/
lemma no_one_EX_three_EY_edges (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2)
    (a1 : Fin Lx) (b1 : Fin Ly) (d1 : Fin 2)
    (a2 : Fin Lx) (b2 : Fin Ly) (d2 : Fin 2)
    (a3 : Fin Lx) (b3 : Fin Ly) (d3 : Fin 2)
    (hne12 : olEY a1 b1 d1 ≠ olEY a2 b2 d2)
    (hne13 : olEY a1 b1 d1 ≠ olEY a3 b3 d3)
    (hne23 : olEY a2 b2 d2 ≠ olEY a3 b3 d3)
    (h1 : cofacial (olEX x y z) (olEY a1 b1 d1))
    (h2 : cofacial (olEX x y z) (olEY a2 b2 d2))
    (h3 : cofacial (olEX x y z) (olEY a3 b3 d3))
    (c12 : cofacial (olEY a1 b1 d1) (olEY a2 b2 d2))
    (c13 : cofacial (olEY a1 b1 d1) (olEY a3 b3 d3)) : False := by
  have hz1 : z = d1 := ((cofacial_EX_EY hLy x a1 y b1 z d1).mp h1).1
  have hz2 : z = d2 := ((cofacial_EX_EY hLy x a2 y b2 z d2).mp h2).1
  have hz3 : z = d3 := ((cofacial_EX_EY hLy x a3 y b3 z d3).mp h3).1
  have hb12 : b1 = b2 := ((cofacial_EY_EY a1 a2 b1 b2 d1 d2).mp c12).1
  have hb13 : b1 = b3 := ((cofacial_EY_EY a1 a3 b1 b3 d1 d3).mp c13).1
  have hd12 : d1 = d2 := hz1.symm.trans hz2
  have hd13 : d1 = d3 := hz1.symm.trans hz3
  have ha1 : a1 = x ∨ a1 = olNextX (Lx:=Lx) x :=
    ((cofacial_EX_EY hLy x a1 y b1 z d1).mp h1).2.2
  have ha2 : a2 = x ∨ a2 = olNextX (Lx:=Lx) x :=
    ((cofacial_EX_EY hLy x a2 y b2 z d2).mp h2).2.2
  have ha3 : a3 = x ∨ a3 = olNextX (Lx:=Lx) x :=
    ((cofacial_EX_EY hLy x a3 y b3 z d3).mp h3).2.2
  have hneA12 : a1 ≠ a2 := by
    intro h
    apply hne12
    simp [h, hb12, hd12]
  have hneA13 : a1 ≠ a3 := by
    intro h
    apply hne13
    simp [h, hb13, hd13]
  have hneA23 : a2 ≠ a3 := by
    intro h
    apply hne23
    have hb23 : b2 = b3 := hb12.symm.trans hb13
    have hd23 : d2 = d3 := hd12.symm.trans hd13
    simp [h, hb23, hd23]
  exact three_values_from_two_next hLx x a1 a2 a3 ha1 ha2 ha3 hneA12 hneA13 hneA23

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_three_EX_one_EY_edges` with the stated hypotheses. -/
lemma no_three_EX_one_EY_edges (_hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2)
    (a1 : Fin Lx) (b1 : Fin Ly) (c1 : Fin 2)
    (a2 : Fin Lx) (b2 : Fin Ly) (c2 : Fin 2)
    (a3 : Fin Lx) (b3 : Fin Ly) (c3 : Fin 2)
    (hne12 : olEX a1 b1 c1 ≠ olEX a2 b2 c2)
    (hne13 : olEX a1 b1 c1 ≠ olEX a3 b3 c3)
    (hne23 : olEX a2 b2 c2 ≠ olEX a3 b3 c3)
    (h1 : cofacial (olEX a1 b1 c1) (olEY x y z))
    (h2 : cofacial (olEX a2 b2 c2) (olEY x y z))
    (h3 : cofacial (olEX a3 b3 c3) (olEY x y z))
    (c12 : cofacial (olEX a1 b1 c1) (olEX a2 b2 c2))
    (c13 : cofacial (olEX a1 b1 c1) (olEX a3 b3 c3)) : False := by
  have hz1 : c1 = z := ((cofacial_EX_EY hLy a1 x b1 y c1 z).mp h1).1
  have hz2 : c2 = z := ((cofacial_EX_EY hLy a2 x b2 y c2 z).mp h2).1
  have hz3 : c3 = z := ((cofacial_EX_EY hLy a3 x b3 y c3 z).mp h3).1
  have ha12 : a1 = a2 := ((cofacial_EX_EX a1 a2 b1 b2 c1 c2).mp c12).1
  have ha13 : a1 = a3 := ((cofacial_EX_EX a1 a3 b1 b3 c1 c3).mp c13).1
  have hc12 : c1 = c2 := hz1.trans hz2.symm
  have hc13 : c1 = c3 := hz1.trans hz3.symm
  have hb1 : y = b1 ∨ y = olPrevY (Ly:=Ly) b1 :=
    ((cofacial_EX_EY hLy a1 x b1 y c1 z).mp h1).2.1
  have hb2 : y = b2 ∨ y = olPrevY (Ly:=Ly) b2 :=
    ((cofacial_EX_EY hLy a2 x b2 y c2 z).mp h2).2.1
  have hb3 : y = b3 ∨ y = olPrevY (Ly:=Ly) b3 :=
    ((cofacial_EX_EY hLy a3 x b3 y c3 z).mp h3).2.1
  have hneB12 : b1 ≠ b2 := by
    intro h
    apply hne12
    simp [ha12, h, hc12]
  have hneB13 : b1 ≠ b3 := by
    intro h
    apply hne13
    simp [ha13, h, hc13]
  have hneB23 : b2 ≠ b3 := by
    intro h
    apply hne23
    have ha23 : a2 = a3 := ha12.symm.trans ha13
    have hc23 : c2 = c3 := hc12.symm.trans hc13
    simp [ha23, h, hc23]
  exact three_values_from_two_prev hLy y b1 b2 b3 hb1 hb2 hb3 hneB12 hneB13 hneB23

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.two_values_nextX_eq` with the stated hypotheses. -/
lemma two_values_nextX_eq (x a b : Fin Lx)
    (ha : a = x ∨ a = olNextX (Lx:=Lx) x)
    (hb : b = x ∨ b = olNextX (Lx:=Lx) x)
    (hne : a ≠ b) :
    (a = x ∧ b = olNextX (Lx:=Lx) x) ∨
      (a = olNextX (Lx:=Lx) x ∧ b = x) := by
  by_cases hax : a = x
  · left
    refine ⟨hax, ?_⟩
    rcases hb with hb | hb
    · exact False.elim (hne (hax.trans hb.symm))
    · exact hb
  · right
    have haN : a = olNextX (Lx:=Lx) x := by
      rcases ha with h | h
      · exact False.elim (hax h)
      · exact h
    refine ⟨haN, ?_⟩
    rcases hb with hb | hb
    · exact hb
    · exact False.elim (hne (haN.trans hb.symm))

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.two_values_nextY_eq` with the stated hypotheses. -/
lemma two_values_nextY_eq (y a b : Fin Ly)
    (ha : a = y ∨ a = olNextY (Ly:=Ly) y)
    (hb : b = y ∨ b = olNextY (Ly:=Ly) y)
    (hne : a ≠ b) :
    (a = y ∧ b = olNextY (Ly:=Ly) y) ∨
      (a = olNextY (Ly:=Ly) y ∧ b = y) := by
  by_cases hay : a = y
  · left
    refine ⟨hay, ?_⟩
    rcases hb with hb | hb
    · exact False.elim (hne (hay.trans hb.symm))
    · exact hb
  · right
    have haN : a = olNextY (Ly:=Ly) y := by
      rcases ha with h | h
      · exact False.elim (hay h)
      · exact h
    refine ⟨haN, ?_⟩
    rcases hb with hb | hb
    · exact hb
    · exact False.elim (hne (haN.trans hb.symm))

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.two_EX_two_EY_face` with the stated hypotheses. -/
lemma two_EX_two_EY_face (_hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (u : Fin Lx) (s : Fin Ly) (z : Fin 2)
    (v1 v2 : Fin Ly) (w1 w2 : Fin Lx)
    (hneX : olEX u v1 z ≠ olEX u v2 z)
    (hneY : olEY w1 s z ≠ olEY w2 s z)
    (hx1y1 : cofacial (olEX u v1 z) (olEY w1 s z))
    (hx1y2 : cofacial (olEX u v1 z) (olEY w2 s z))
    (hx2y1 : cofacial (olEX u v2 z) (olEY w1 s z))
    (_hx2y2 : cofacial (olEX u v2 z) (olEY w2 s z)) :
    ∃ f : OLFace Lx Ly 2,
      ({olEX u v1 z, olEX u v2 z, olEY w1 s z, olEY w2 s z} :
        Finset (OLEdge Lx Ly 2)) = olFaceBoundary f := by
  have hw1 : w1 = u ∨ w1 = olNextX (Lx:=Lx) u :=
    ((cofacial_EX_EY hLy u w1 v1 s z z).mp hx1y1).2.2
  have hw2 : w2 = u ∨ w2 = olNextX (Lx:=Lx) u :=
    ((cofacial_EX_EY hLy u w2 v1 s z z).mp hx1y2).2.2
  have hwne : w1 ≠ w2 := by
    intro hw
    apply hneY
    simp [hw]
  have hv1cond : s = v1 ∨ s = olPrevY (Ly:=Ly) v1 :=
    ((cofacial_EX_EY hLy u w1 v1 s z z).mp hx1y1).2.1
  have hv2cond : s = v2 ∨ s = olPrevY (Ly:=Ly) v2 :=
    ((cofacial_EX_EY hLy u w1 v2 s z z).mp hx2y1).2.1
  have hv1 : v1 = s ∨ v1 = olNextY (Ly:=Ly) s := by
    rcases hv1cond with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        v1 = olNextY (olPrevY (Ly:=Ly) v1) := (olNextY_prevY (Ly:=Ly) hLy v1).symm
        _ = olNextY (Ly:=Ly) s := by rw [← h]
  have hv2 : v2 = s ∨ v2 = olNextY (Ly:=Ly) s := by
    rcases hv2cond with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        v2 = olNextY (olPrevY (Ly:=Ly) v2) := (olNextY_prevY (Ly:=Ly) hLy v2).symm
        _ = olNextY (Ly:=Ly) s := by rw [← h]
  have hvne : v1 ≠ v2 := by
    intro hv
    apply hneX
    simp [hv]
  rcases two_values_nextX_eq u w1 w2 hw1 hw2 hwne with ⟨hwu1, hwu2⟩ | ⟨hwu1, hwu2⟩ <;>
  rcases two_values_nextY_eq s v1 v2 hv1 hv2 hvne with ⟨hvs1, hvs2⟩ | ⟨hvs1, hvs2⟩ <;>
  refine ⟨olFXY u s z, ?_⟩
  all_goals
    rw [hwu1, hwu2, hvs1, hvs2]
    ext e
    simp [olFXY, olFaceBoundary, olEX, olEY, olEZ]
    tauto

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Ly : Nat} [NeZero Ly]

def gridRel (p q : Fin Ly × Fin 2) : Prop :=
  p.1 = q.1 ∨
    (p.2 = q.2 ∧ (q.1 = olNextY (Ly:=Ly) p.1 ∨ p.1 = olNextY (Ly:=Ly) q.1))

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_four_grid` with the stated hypotheses. -/
lemma no_four_grid (hLy : 3 ≤ Ly) (S : Finset (Fin Ly × Fin 2))
    (hcard : S.card = 4)
    (hpair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → gridRel p q) : False := by
  classical
  let T0 : Finset (Fin Ly × Fin 2) := S.filter (fun p => p.2 = 0)
  let T1 : Finset (Fin Ly × Fin 2) := S.filter (fun p => p.2 = 1)
  have hT1eq : S.filter (fun p => ¬ p.2 = 0) = T1 := by
    ext p
    simp only [T1, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hne⟩
      have hz : p.2 = 1 := by
        apply Fin.ext
        have h0 : p.2.val ≠ 0 := by
          intro hv
          exact hne (Fin.ext hv)
        have := p.2.isLt
        omega
      exact ⟨hp, hz⟩
    · rintro ⟨hp, hz⟩
      exact ⟨hp, by rw [hz]; decide⟩
  have hpart : T0.card + T1.card = 4 := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.2 = 0)
    rw [hT1eq] at h
    rw [hcard] at h
    omega
  by_cases hT0 : T0.Nonempty
  · by_cases hT1 : T1.Nonempty
    · obtain ⟨p, hpT0⟩ := hT0
      obtain ⟨q, hqT1⟩ := hT1
      have hpS : p ∈ S := (Finset.mem_filter.mp hpT0).1
      have hpz : p.2 = 0 := (Finset.mem_filter.mp hpT0).2
      have hqS : q ∈ S := (Finset.mem_filter.mp hqT1).1
      have hqz : q.2 = 1 := (Finset.mem_filter.mp hqT1).2
      have hT0le : T0.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxz : x.2 = 0 := (Finset.mem_filter.mp hx).2
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hyz : y.2 = 0 := (Finset.mem_filter.mp hy).2
        have hxq : x.1 = q.1 := by
          have hR := hpair x hxS q hqS (by intro h; rw [h] at hxz; omega)
          rcases hR with h | ⟨hz, _⟩
          · exact h
          · rw [hxz, hqz] at hz
            exact False.elim ((by decide : ¬ (0 : Fin 2) = 1) hz)
        have hyq : y.1 = q.1 := by
          have hR := hpair y hyS q hqS (by intro h; rw [h] at hyz; omega)
          rcases hR with h | ⟨hz, _⟩
          · exact h
          · rw [hyz, hqz] at hz
            exact False.elim ((by decide : ¬ (0 : Fin 2) = 1) hz)
        ext <;> simp [hxq, hyq, hxz, hyz]
      have hT1le : T1.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxz : x.2 = 1 := (Finset.mem_filter.mp hx).2
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hyz : y.2 = 1 := (Finset.mem_filter.mp hy).2
        have hxp : x.1 = p.1 := by
          have hR := hpair p hpS x hxS (by intro h; rw [h] at hpz; omega)
          rcases hR with h | ⟨hz, _⟩
          · exact h.symm
          · rw [hpz, hxz] at hz
            exact False.elim ((by decide : ¬ (0 : Fin 2) = 1) hz)
        have hyp : y.1 = p.1 := by
          have hR := hpair p hpS y hyS (by intro h; rw [h] at hpz; omega)
          rcases hR with h | ⟨hz, _⟩
          · exact h.symm
          · rw [hpz, hyz] at hz
            exact False.elim ((by decide : ¬ (0 : Fin 2) = 1) hz)
        ext <;> simp [hxp, hyp, hxz, hyz]
      omega
    · have hT1zero : T1.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hT1)
      have hT0four : T0.card = 4 := by omega
      have hsame : ∀ p ∈ S, p.2 = 0 := by
        intro p hp
        by_contra hz
        have hz1 : p.2 = 1 := by
          have := p.2.isLt
          have hval : p.2.val ≠ 0 := by
            intro hv
            apply hz
            exact Fin.ext hv
          omega
        have hmem : p ∈ T1 := Finset.mem_filter.mpr ⟨hp, hz1⟩
        rw [Finset.card_eq_zero.mp hT1zero] at hmem
        simp at hmem
      -- all points have z=0
      obtain ⟨p0, hp0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hp0z : p0.2 = 0 := hsame p0 hp0S
      let C : Finset (Fin Ly × Fin 2) :=
        {(olNextY (Ly:=Ly) p0.1, 0), (olPrevY (Ly:=Ly) p0.1, 0)}
      have hsub : S.erase p0 ⊆ C := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
        have hpne : p ≠ p0 := (Finset.mem_erase.mp hp).1
        have hR := hpair p hpS p0 hp0S hpne
        have hpz : p.2 = 0 := hsame p hpS
        rcases hR with hy | ⟨_, hadj⟩
        · exfalso
          apply hpne
          ext <;> simp [hy, hpz, hp0z]
        · rcases hadj with hnext | hnext
          · -- p0.1 = nextY p.1
            simp only [C, Finset.mem_insert, Finset.mem_singleton]
            have hp1 : p.1 = olPrevY (Ly:=Ly) p0.1 := by
              calc
                p.1 = olPrevY (olNextY (Ly:=Ly) p.1) := (olPrevY_nextY (Ly:=Ly) hLy p.1).symm
                _ = olPrevY (Ly:=Ly) p0.1 := by rw [← hnext]
            right
            ext <;> simp [hp1, hpz]
          · -- p.1 = nextY p0.1
            simp only [C, Finset.mem_insert, Finset.mem_singleton]
            left
            ext <;> simp [hnext, hpz]
      have hCcard : C.card ≤ 2 := by
        dsimp [C]
        exact Finset.card_le_two
      have herase : (S.erase p0).card ≤ 2 := le_trans (Finset.card_le_card hsub) hCcard
      have hScard : S.card = (S.erase p0).card + 1 := by
        rw [Finset.card_erase_of_mem hp0S]
        have hpos : 0 < S.card := by omega
        omega
      omega
  · have hT0zero : T0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hT0)
    have hT1four : T1.card = 4 := by omega
    have hsame : ∀ p ∈ S, p.2 = 1 := by
      intro p hp
      by_contra hz
      have hz0 : p.2 = 0 := by
        have hval : p.2.val ≠ 1 := by
          intro hv
          apply hz
          exact Fin.ext hv
        have := p.2.isLt
        omega
      have hmem : p ∈ T0 := Finset.mem_filter.mpr ⟨hp, hz0⟩
      rw [Finset.card_eq_zero.mp hT0zero] at hmem
      simp at hmem
    obtain ⟨p0, hp0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hp0z : p0.2 = 1 := hsame p0 hp0S
    let C : Finset (Fin Ly × Fin 2) :=
      {(olNextY (Ly:=Ly) p0.1, 1), (olPrevY (Ly:=Ly) p0.1, 1)}
    have hsub : S.erase p0 ⊆ C := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
      have hpne : p ≠ p0 := (Finset.mem_erase.mp hp).1
      have hR := hpair p hpS p0 hp0S hpne
      have hpz : p.2 = 1 := hsame p hpS
      rcases hR with hy | ⟨_, hadj⟩
      · exfalso
        apply hpne
        ext <;> simp [hy, hpz, hp0z]
      · rcases hadj with hnext | hnext
        · have hp1 : p.1 = olPrevY (Ly:=Ly) p0.1 := by
            calc
              p.1 = olPrevY (olNextY (Ly:=Ly) p.1) := (olPrevY_nextY (Ly:=Ly) hLy p.1).symm
              _ = olPrevY (Ly:=Ly) p0.1 := by rw [← hnext]
          simp only [C, Finset.mem_insert, Finset.mem_singleton]
          right
          ext <;> simp [hp1, hpz]
        · simp only [C, Finset.mem_insert, Finset.mem_singleton]
          left
          ext <;> simp [hnext, hpz]
    have hCcard : C.card ≤ 2 := by
      dsimp [C]
      exact Finset.card_le_two
    have herase : (S.erase p0).card ≤ 2 := le_trans (Finset.card_le_card hsub) hCcard
    have hScard : S.card = (S.erase p0).card + 1 := by
      rw [Finset.card_erase_of_mem hp0S]
      have hpos : 0 < S.card := by omega
      omega
    omega

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.gridRel_symm` with the stated hypotheses. -/
lemma gridRel_symm {p q : Fin Ly × Fin 2} (h : gridRel (Ly:=Ly) p q) :
    gridRel (Ly:=Ly) q p := by
  rcases h with h | ⟨hz, hnext⟩
  · exact Or.inl h.symm
  · refine Or.inr ⟨hz.symm, ?_⟩
    rcases hnext with hnext | hnext
    · exact Or.inr hnext
    · exact Or.inl hnext

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.gridRel_of_EX` with the stated hypotheses. -/
lemma gridRel_of_EX (_hLy : 3 ≤ Ly) (x : Fin Lx) {y y' : Fin Ly} {z z' : Fin 2}
    (h : cofacial (olEX x y z) (olEX x y' z')) :
    gridRel (Ly:=Ly) (y, z) (y', z') := by
  have hc := (cofacial_EX_EX x x y y' z z').mp h
  rcases hc with ⟨_, hc⟩
  simpa [gridRel] using hc

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.gridRel_of_EY` with the stated hypotheses. -/
lemma gridRel_of_EY (_hLx : 3 ≤ Lx) (y : Fin Ly) {x x' : Fin Lx} {z z' : Fin 2}
    (h : cofacial (olEY x y z) (olEY x' y z')) :
    gridRel (Ly:=Lx) (x, z) (x', z') := by
  have hc := (cofacial_EY_EY x x' y y z z').mp h
  rcases hc with ⟨_, hc⟩
  simpa [gridRel, olNextX, olNextY] using hc

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_four_EX_edges` with the stated hypotheses. -/
lemma no_four_EX_edges (hLy : 3 ≤ Ly)
    (x1 : Fin Lx) (y1 : Fin Ly) (z1 : Fin 2)
    (x2 : Fin Lx) (y2 : Fin Ly) (z2 : Fin 2)
    (x3 : Fin Lx) (y3 : Fin Ly) (z3 : Fin 2)
    (x4 : Fin Lx) (y4 : Fin Ly) (z4 : Fin 2)
    (hne12 : olEX x1 y1 z1 ≠ olEX x2 y2 z2)
    (hne13 : olEX x1 y1 z1 ≠ olEX x3 y3 z3)
    (hne14 : olEX x1 y1 z1 ≠ olEX x4 y4 z4)
    (hne23 : olEX x2 y2 z2 ≠ olEX x3 y3 z3)
    (hne24 : olEX x2 y2 z2 ≠ olEX x4 y4 z4)
    (hne34 : olEX x3 y3 z3 ≠ olEX x4 y4 z4)
    (c12 : cofacial (olEX x1 y1 z1) (olEX x2 y2 z2))
    (c13 : cofacial (olEX x1 y1 z1) (olEX x3 y3 z3))
    (c14 : cofacial (olEX x1 y1 z1) (olEX x4 y4 z4))
    (c23 : cofacial (olEX x2 y2 z2) (olEX x3 y3 z3))
    (c24 : cofacial (olEX x2 y2 z2) (olEX x4 y4 z4))
    (c34 : cofacial (olEX x3 y3 z3) (olEX x4 y4 z4)) : False := by
  have hx12 : x1 = x2 := ((cofacial_EX_EX x1 x2 y1 y2 z1 z2).mp c12).1
  have hx13 : x1 = x3 := ((cofacial_EX_EX x1 x3 y1 y3 z1 z3).mp c13).1
  have hx14 : x1 = x4 := ((cofacial_EX_EX x1 x4 y1 y4 z1 z4).mp c14).1
  subst x2; subst x3; subst x4
  let p1 : Fin Ly × Fin 2 := (y1, z1)
  let p2 : Fin Ly × Fin 2 := (y2, z2)
  let p3 : Fin Ly × Fin 2 := (y3, z3)
  let p4 : Fin Ly × Fin 2 := (y4, z4)
  have hp12 : p1 ≠ p2 := by
    intro h
    apply hne12
    have h' : p1 = p2 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p1, p2] at hy hz
    simp [hy, hz]
  have hp13 : p1 ≠ p3 := by
    intro h
    apply hne13
    have h' : p1 = p3 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p1, p3] at hy hz
    simp [hy, hz]
  have hp14 : p1 ≠ p4 := by
    intro h
    apply hne14
    have h' : p1 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p1, p4] at hy hz
    simp [hy, hz]
  have hp23 : p2 ≠ p3 := by
    intro h
    apply hne23
    have h' : p2 = p3 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p2, p3] at hy hz
    simp [hy, hz]
  have hp24 : p2 ≠ p4 := by
    intro h
    apply hne24
    have h' : p2 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p2, p4] at hy hz
    simp [hy, hz]
  have hp34 : p3 ≠ p4 := by
    intro h
    apply hne34
    have h' : p3 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hy, hz⟩
    simp [p3, p4] at hy hz
    simp [hy, hz]
  let S : Finset (Fin Ly × Fin 2) := {p1, p2, p3, p4}
  have hcard : S.card = 4 := by simp [S, hp12, hp13, hp14, hp23, hp24, hp34]
  have hg12 : gridRel (Ly:=Ly) p1 p2 := by
    simpa [p1, p2] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c12
  have hg13 : gridRel (Ly:=Ly) p1 p3 := by
    simpa [p1, p3] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c13
  have hg14 : gridRel (Ly:=Ly) p1 p4 := by
    simpa [p1, p4] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c14
  have hg23 : gridRel (Ly:=Ly) p2 p3 := by
    simpa [p2, p3] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c23
  have hg24 : gridRel (Ly:=Ly) p2 p4 := by
    simpa [p2, p4] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c24
  have hg34 : gridRel (Ly:=Ly) p3 p4 := by
    simpa [p3, p4] using gridRel_of_EX (Lx:=Lx) (Ly:=Ly) hLy x1 c34
  have hpair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → gridRel (Ly:=Ly) p q := by
    intro p hp q hq hpq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (hpq rfl)
      | exact hg12
      | exact gridRel_symm hg12
      | exact hg13
      | exact gridRel_symm hg13
      | exact hg14
      | exact gridRel_symm hg14
      | exact hg23
      | exact gridRel_symm hg23
      | exact hg24
      | exact gridRel_symm hg24
      | exact hg34
      | exact gridRel_symm hg34
  exact no_four_grid (Ly:=Ly) hLy S hcard hpair

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_four_EY_edges` with the stated hypotheses. -/
lemma no_four_EY_edges (hLx : 3 ≤ Lx)
    (x1 : Fin Lx) (y1 : Fin Ly) (z1 : Fin 2)
    (x2 : Fin Lx) (y2 : Fin Ly) (z2 : Fin 2)
    (x3 : Fin Lx) (y3 : Fin Ly) (z3 : Fin 2)
    (x4 : Fin Lx) (y4 : Fin Ly) (z4 : Fin 2)
    (hne12 : olEY x1 y1 z1 ≠ olEY x2 y2 z2)
    (hne13 : olEY x1 y1 z1 ≠ olEY x3 y3 z3)
    (hne14 : olEY x1 y1 z1 ≠ olEY x4 y4 z4)
    (hne23 : olEY x2 y2 z2 ≠ olEY x3 y3 z3)
    (hne24 : olEY x2 y2 z2 ≠ olEY x4 y4 z4)
    (hne34 : olEY x3 y3 z3 ≠ olEY x4 y4 z4)
    (c12 : cofacial (olEY x1 y1 z1) (olEY x2 y2 z2))
    (c13 : cofacial (olEY x1 y1 z1) (olEY x3 y3 z3))
    (c14 : cofacial (olEY x1 y1 z1) (olEY x4 y4 z4))
    (c23 : cofacial (olEY x2 y2 z2) (olEY x3 y3 z3))
    (c24 : cofacial (olEY x2 y2 z2) (olEY x4 y4 z4))
    (c34 : cofacial (olEY x3 y3 z3) (olEY x4 y4 z4)) : False := by
  have hy12 : y1 = y2 := ((cofacial_EY_EY x1 x2 y1 y2 z1 z2).mp c12).1
  have hy13 : y1 = y3 := ((cofacial_EY_EY x1 x3 y1 y3 z1 z3).mp c13).1
  have hy14 : y1 = y4 := ((cofacial_EY_EY x1 x4 y1 y4 z1 z4).mp c14).1
  subst y2; subst y3; subst y4
  let p1 : Fin Lx × Fin 2 := (x1, z1)
  let p2 : Fin Lx × Fin 2 := (x2, z2)
  let p3 : Fin Lx × Fin 2 := (x3, z3)
  let p4 : Fin Lx × Fin 2 := (x4, z4)
  have hp12 : p1 ≠ p2 := by
    intro h
    apply hne12
    have h' : p1 = p2 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p1, p2] at hx hz
    simp [hx, hz]
  have hp13 : p1 ≠ p3 := by
    intro h
    apply hne13
    have h' : p1 = p3 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p1, p3] at hx hz
    simp [hx, hz]
  have hp14 : p1 ≠ p4 := by
    intro h
    apply hne14
    have h' : p1 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p1, p4] at hx hz
    simp [hx, hz]
  have hp23 : p2 ≠ p3 := by
    intro h
    apply hne23
    have h' : p2 = p3 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p2, p3] at hx hz
    simp [hx, hz]
  have hp24 : p2 ≠ p4 := by
    intro h
    apply hne24
    have h' : p2 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p2, p4] at hx hz
    simp [hx, hz]
  have hp34 : p3 ≠ p4 := by
    intro h
    apply hne34
    have h' : p3 = p4 := h
    rcases (Prod.ext_iff.mp h') with ⟨hx, hz⟩
    simp [p3, p4] at hx hz
    simp [hx, hz]
  let S : Finset (Fin Lx × Fin 2) := {p1, p2, p3, p4}
  have hcard : S.card = 4 := by simp [S, hp12, hp13, hp14, hp23, hp24, hp34]
  have hg12 : gridRel (Ly:=Lx) p1 p2 := by
    simpa [p1, p2] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c12
  have hg13 : gridRel (Ly:=Lx) p1 p3 := by
    simpa [p1, p3] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c13
  have hg14 : gridRel (Ly:=Lx) p1 p4 := by
    simpa [p1, p4] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c14
  have hg23 : gridRel (Ly:=Lx) p2 p3 := by
    simpa [p2, p3] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c23
  have hg24 : gridRel (Ly:=Lx) p2 p4 := by
    simpa [p2, p4] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c24
  have hg34 : gridRel (Ly:=Lx) p3 p4 := by
    simpa [p3, p4] using gridRel_of_EY (Lx:=Lx) (Ly:=Ly) hLx y1 c34
  have hpair : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → gridRel (Ly:=Lx) p q := by
    intro p hp q hq hpq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact False.elim (hpq rfl)
      | exact hg12
      | exact gridRel_symm hg12
      | exact hg13
      | exact gridRel_symm hg13
      | exact hg14
      | exact gridRel_symm hg14
      | exact hg23
      | exact gridRel_symm hg23
      | exact hg24
      | exact gridRel_symm hg24
      | exact hg34
      | exact gridRel_symm hg34
  exact no_four_grid (Ly:=Lx) hLx S hcard hpair

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.two_EX_two_EY_edges_face` with the stated hypotheses. -/
lemma two_EX_two_EY_edges_face (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x1 : Fin Lx) (y1 : Fin Ly) (z1 : Fin 2)
    (x2 : Fin Lx) (y2 : Fin Ly) (z2 : Fin 2)
    (a1 : Fin Lx) (b1 : Fin Ly) (c1 : Fin 2)
    (a2 : Fin Lx) (b2 : Fin Ly) (c2 : Fin 2)
    (hneEX : olEX x1 y1 z1 ≠ olEX x2 y2 z2)
    (hneEY : olEY a1 b1 c1 ≠ olEY a2 b2 c2)
    (hXX : cofacial (olEX x1 y1 z1) (olEX x2 y2 z2))
    (hYY : cofacial (olEY a1 b1 c1) (olEY a2 b2 c2))
    (h11 : cofacial (olEX x1 y1 z1) (olEY a1 b1 c1))
    (h12 : cofacial (olEX x1 y1 z1) (olEY a2 b2 c2))
    (h21 : cofacial (olEX x2 y2 z2) (olEY a1 b1 c1))
    (h22 : cofacial (olEX x2 y2 z2) (olEY a2 b2 c2)) :
    ∃ f : OLFace Lx Ly 2,
      ({olEX x1 y1 z1, olEX x2 y2 z2,
        olEY a1 b1 c1, olEY a2 b2 c2} : Finset (OLEdge Lx Ly 2)) =
        olFaceBoundary f := by
  have hx12 : x1 = x2 := ((cofacial_EX_EX x1 x2 y1 y2 z1 z2).mp hXX).1
  have hb12 : b1 = b2 := ((cofacial_EY_EY a1 a2 b1 b2 c1 c2).mp hYY).1
  have hz11 : z1 = c1 := ((cofacial_EX_EY hLy x1 a1 y1 b1 z1 c1).mp h11).1
  have hz12 : z1 = c2 := ((cofacial_EX_EY hLy x1 a2 y1 b2 z1 c2).mp h12).1
  have hz21 : z2 = c1 := ((cofacial_EX_EY hLy x2 a1 y2 b1 z2 c1).mp h21).1
  have hz22 : z2 = c2 := ((cofacial_EX_EY hLy x2 a2 y2 b2 z2 c2).mp h22).1
  have hx21 : x2 = x1 := hx12.symm
  have hz21' : z2 = z1 := hz21.trans hz11.symm
  have hb21 : b2 = b1 := hb12.symm
  have hc11 : c1 = z1 := hz11.symm
  have hc22 : c2 = z1 := hz12.symm
  have hneEX' : olEX x1 y1 z1 ≠ olEX x1 y2 z1 := by
    intro h
    apply hneEX
    rw [hx21, hz21']
    exact h
  have hneEY' : olEY a1 b1 z1 ≠ olEY a2 b1 z1 := by
    intro h
    apply hneEY
    rw [hb21, hc11, hc22]
    exact h
  have h11' : cofacial (olEX x1 y1 z1) (olEY a1 b1 z1) := by
    simpa [hc11] using h11
  have h12' : cofacial (olEX x1 y1 z1) (olEY a2 b1 z1) := by
    simpa [hb21, hc22] using h12
  have h21' : cofacial (olEX x1 y2 z1) (olEY a1 b1 z1) := by
    simpa [hx21, hz21', hc11] using h21
  have h22' : cofacial (olEX x1 y2 z1) (olEY a2 b1 z1) := by
    simpa [hx21, hz21', hb21, hc22] using h22
  obtain ⟨f, hf⟩ := two_EX_two_EY_face hLx hLy x1 b1 z1 y1 y2 a1 a2
    hneEX' hneEY' h11' h12' h21' h22'
  exact ⟨f, by simpa [hx21, hz21', hb21, hc11, hc22] using hf⟩

end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.cofacial_symm` with the stated hypotheses. -/
lemma cofacial_symm {e e' : OLEdge Lx Ly 2} (h : cofacial e e') : cofacial e' e := by
  rcases h with ⟨f, he, he'⟩
  exact ⟨f, he', he⟩

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.four_pairwise_cofacial_are_face` with the stated hypotheses. -/
theorem four_pairwise_cofacial_are_face (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (e1 e2 e3 e4 : OLEdge Lx Ly 2)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne14 : e1 ≠ e4)
    (hne23 : e2 ≠ e3) (hne24 : e2 ≠ e4) (hne34 : e3 ≠ e4)
    (hhor1 : (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e1 = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e1 = olEY x y z))
    (hhor2 : (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e2 = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e2 = olEY x y z))
    (hhor3 : (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e3 = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e3 = olEY x y z))
    (hhor4 : (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e4 = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e4 = olEY x y z))
    (c12 : cofacial e1 e2) (c13 : cofacial e1 e3) (c14 : cofacial e1 e4)
    (c23 : cofacial e2 e3) (c24 : cofacial e2 e4) (c34 : cofacial e3 e4) :
    ∃ f : OLFace Lx Ly 2, ({e1,e2,e3,e4} : Finset (OLEdge Lx Ly 2)) = olFaceBoundary f := by
  rcases hhor1 with ⟨x1,y1,z1,rfl⟩ | ⟨a1,b1,c1,rfl⟩ <;>
  rcases hhor2 with ⟨x2,y2,z2,rfl⟩ | ⟨a2,b2,c2,rfl⟩ <;>
  rcases hhor3 with ⟨x3,y3,z3,rfl⟩ | ⟨a3,b3,c3,rfl⟩ <;>
  rcases hhor4 with ⟨x4,y4,z4,rfl⟩ | ⟨a4,b4,c4,rfl⟩
  ·
    exact False.elim (no_four_EX_edges hLy x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 hne12 hne13 hne14 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34)
  ·
    exact False.elim (no_three_EX_one_EY_edges hLx hLy a4 b4 c4 x1 y1 z1 x2 y2 z2 x3 y3 z3 hne12 hne13 hne23 c14 c24 c34 c12 c13)
  ·
    exact False.elim (no_three_EX_one_EY_edges hLx hLy a3 b3 c3 x1 y1 z1 x2 y2 z2 x4 y4 z4 hne12 hne14 hne24 c13 c23 (cofacial_symm c34) c12 c14)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x1 y1 z1 x2 y2 z2 a3 b3 c3 a4 b4 c4 hne12 hne34 c12 c34 c13 c14 c23 c24
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_three_EX_one_EY_edges hLx hLy a2 b2 c2 x1 y1 z1 x3 y3 z3 x4 y4 z4 hne13 hne14 hne34 c12 (cofacial_symm c23) (cofacial_symm c24) c13 c14)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x1 y1 z1 x3 y3 z3 a2 b2 c2 a4 b4 c4 hne13 hne24 c13 c24 c12 c14 (cofacial_symm c23) c34
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x1 y1 z1 x4 y4 z4 a2 b2 c2 a3 b3 c3 hne14 hne23 c14 c23 c12 c13 (cofacial_symm c24) (cofacial_symm c34)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges hLx hLy x1 y1 z1 a2 b2 c2 a3 b3 c3 a4 b4 c4 hne23 hne24 hne34 c12 c13 c14 c23 c24)
  ·
    exact False.elim (no_three_EX_one_EY_edges hLx hLy a1 b1 c1 x2 y2 z2 x3 y3 z3 x4 y4 z4 hne23 hne24 hne34 (cofacial_symm c12) (cofacial_symm c13) (cofacial_symm c14) c23 c24)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x2 y2 z2 x3 y3 z3 a1 b1 c1 a4 b4 c4 hne23 hne14 c23 c14 (cofacial_symm c12) c24 (cofacial_symm c13) c34
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x2 y2 z2 x4 y4 z4 a1 b1 c1 a3 b3 c3 hne24 hne13 c24 c13 (cofacial_symm c12) c23 (cofacial_symm c14) (cofacial_symm c34)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges hLx hLy x2 y2 z2 a1 b1 c1 a3 b3 c3 a4 b4 c4 hne13 hne14 hne34 (cofacial_symm c12) c23 c24 c13 c14)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face hLx hLy x3 y3 z3 x4 y4 z4 a1 b1 c1 a2 b2 c2 hne34 hne12 c34 c12 (cofacial_symm c13) (cofacial_symm c23) (cofacial_symm c14) (cofacial_symm c24)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges hLx hLy x3 y3 z3 a1 b1 c1 a2 b2 c2 a4 b4 c4 hne12 hne14 hne24 (cofacial_symm c13) (cofacial_symm c23) c34 c12 c14)
  ·
    exact False.elim (no_one_EX_three_EY_edges hLx hLy x4 y4 z4 a1 b1 c1 a2 b2 c2 a3 b3 c3 hne12 hne13 hne23 (cofacial_symm c14) (cofacial_symm c24) (cofacial_symm c34) c12 c13)
  ·
    exact False.elim (no_four_EY_edges hLx a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 hne12 hne13 hne14 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34)

end SlabWeightFourGeneral
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]

noncomputable instance faceSet_decidablePred (f : OLFace Lx Ly 2) :
    DecidablePred (fun e : OLEdge Lx Ly 2 => f ∈ faceSet e) :=
  fun e => Classical.dec (f ∈ faceSet e)

def support (v : OLEdge Lx Ly 2 → ZMod 2) : Finset (OLEdge Lx Ly 2) :=
  Finset.univ.filter (fun e => v e ≠ 0)

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.support_card_eq_weight` with the stated hypotheses. -/
lemma support_card_eq_weight (v : OLEdge Lx Ly 2 → ZMod 2)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4) :
    (support v).card = 4 := by simpa [support, olBitWeight] using hw

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.support_filter_eq_one` with the stated hypotheses. -/
lemma support_filter_eq_one (v : OLEdge Lx Ly 2 → ZMod 2) (f : OLFace Lx Ly 2) :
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

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.support_even` with the stated hypotheses. -/
lemma support_even (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (f : OLFace Lx Ly 2) :
    Even ((support v).filter (fun e => f ∈ faceSet e)).card := by
  rw [support_filter_eq_one]
  exact face_even_of_hz_zero (Lx:=Lx) (Ly:=Ly) (Lz:=2) v hker f

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.faceBoundary_card_le_four` with the stated hypotheses. -/
lemma faceBoundary_card_le_four (f : OLFace Lx Ly 2) :
    (olFaceBoundary f).card ≤ 4 := by
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩ <;>
    simp [olFaceBoundary] <;> exact Finset.card_le_four

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.face_inter_bound` with the stated hypotheses. -/
lemma face_inter_bound (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (f g : OLFace Lx Ly 2) (hfg : f ≠ g) :
    (olFaceBoundary f ∩ olFaceBoundary g).card ≤ 1 :=
  olFaceBoundary_inter_card_le_one (Lx:=Lx) (Ly:=Ly) hLx hLy f g hfg

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_face_four` with the stated hypotheses. -/
lemma no_face_four (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hS : (support v).card = 4) :
    ∀ f : OLFace Lx Ly 2,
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
    faceSet_card_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=2) hLx hLy (by decide) e
  have hnotsub : ¬ faceSet e ⊆ ({f} : Finset (OLFace Lx Ly 2)) := by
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

end SlabWeightFourGeneral
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]



/-- Source contract for `QecReproduction.SlabWeightFourGeneral.weight_four_edges_degree_three` with the stated hypotheses. -/
lemma weight_four_edges_degree_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4) :
    ∀ e : OLEdge Lx Ly 2, v e ≠ 0 → (faceSet e).card = 3 := by
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have hEven : ∀ f : OLFace Lx Ly 2,
      Even ((S.filter (fun e => f ∈ faceSet e)).card) := by
    intro f
    simpa [S] using support_even v hker f
  have hno4 : ∀ f : OLFace Lx Ly 2,
      ((S.filter (fun e => f ∈ faceSet e)).card) ≠ 4 := by
    intro f
    simpa [S] using no_face_four hLx hLy v hker (by simpa [S] using hS) f
  intro e heS
  have heS' : e ∈ S := by simpa [S, support] using heS
  -- Each face containing e contains exactly one other support edge.
  have hcard_other : ∀ f ∈ faceSet e,
      ((S.filter (fun x => f ∈ faceSet x)).erase e).card = 1 := by
    intro f hf
    let T : Finset (OLEdge Lx Ly 2) := S.filter (fun x => f ∈ faceSet x)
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
  let other : ∀ f, f ∈ faceSet e → OLEdge Lx Ly 2 :=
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
    have hxsub : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly 2)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · apply Finset.mem_inter.mpr
        constructor
        · exact hf_x
        · simpa [hfg] using hg_x
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly 2)).card = 2 := by
      exact Finset.card_pair (Ne.symm hxne)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hxsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound hLx hLy f.1 g.1 (by simpa using hne)
    omega
  let Fs : Finset {f // f ∈ faceSet e} := (faceSet e).attach
  let I : Finset (OLEdge Lx Ly 2) := Fs.image (fun f => other f.1 f.2)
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
  have hge3 : 3 ≤ (faceSet e).card := faceSet_card_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=2) hLx hLy (by decide) e
  omega


/-- Source contract for `QecReproduction.SlabWeightFourGeneral.weight_four_support_horizontal` with the stated hypotheses. -/
lemma weight_four_support_horizontal (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4) :
    ∀ e : OLEdge Lx Ly 2, v e ≠ 0 →
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e = olEX x y z) ∨
      (∃ (x : Fin Lx) (y : Fin Ly), ∃ z : Fin 2, e = olEY x y z) := by
  intro e he
  exact (faceSet_card_eq_three_iff_horizontal hLx hLy e).mp
    (weight_four_edges_degree_three hLx hLy v hker hw e he)

end SlabWeightFourGeneral
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection SlabXDistantFour

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.weight_four_support_pairwise_cofacial` with the stated hypotheses. -/
lemma weight_four_support_pairwise_cofacial (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4) :
    ∀ e e' : OLEdge Lx Ly 2, e ∈ support v → e' ∈ support v → e ≠ e' →
      cofacial e e' := by
  intro e e' he he' hne
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have heS : e ∈ S := by simpa [S] using he
  have heS' : e' ∈ S := by simpa [S] using he'
  have hve : v e ≠ 0 := (Finset.mem_filter.mp heS).2
  have hdeg : (faceSet e).card = 3 :=
    weight_four_edges_degree_three hLx hLy v hker hw e hve
  by_contra hcof
  let T : OLFace Lx Ly 2 → Finset (OLEdge Lx Ly 2) :=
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
      have := no_face_four hLx hLy v hker hS f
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
  let other : ∀ f, f ∈ faceSet e → OLEdge Lx Ly 2 :=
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
    have hsub : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly 2)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · refine Finset.mem_inter.mpr ⟨hf_o, ?_⟩
        simpa [hfg] using hg_o
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge Lx Ly 2)).card = 2 :=
      Finset.card_pair (Ne.symm ho_ne_e)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound hLx hLy f.1 g.1 hfne
    omega
  let Fs : Finset {f // f ∈ faceSet e} := (faceSet e).attach
  let I : Finset (OLEdge Lx Ly 2) := Fs.image (fun f => other f.1 f.2)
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

end SlabWeightFourGeneral
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_weight_four_ker_aux` with the stated hypotheses. -/
lemma no_weight_four_ker_aux (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4) : False := by
  have hS : (support v).card = 4 := support_card_eq_weight v hw
  obtain ⟨e1, e2, e3, e4, hne12, hne13, hne14, hne23, hne24, hne34, hs⟩ :=
    Finset.card_eq_four.mp hS
  have he1 : e1 ∈ support v := by rw [hs]; simp
  have he2 : e2 ∈ support v := by rw [hs]; simp
  have he3 : e3 ∈ support v := by rw [hs]; simp
  have he4 : e4 ∈ support v := by rw [hs]; simp
  have hv1 : v e1 ≠ 0 := by simpa [support] using he1
  have hv2 : v e2 ≠ 0 := by simpa [support] using he2
  have hv3 : v e3 ≠ 0 := by simpa [support] using he3
  have hv4 : v e4 ≠ 0 := by simpa [support] using he4
  have hhor1 := weight_four_support_horizontal hLx hLy v hker hw e1 hv1
  have hhor2 := weight_four_support_horizontal hLx hLy v hker hw e2 hv2
  have hhor3 := weight_four_support_horizontal hLx hLy v hker hw e3 hv3
  have hhor4 := weight_four_support_horizontal hLx hLy v hker hw e4 hv4
  have c12 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e1 e2 he1 he2 hne12
  have c13 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e1 e3 he1 he3 hne13
  have c14 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e1 e4 he1 he4 hne14
  have c23 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e2 e3 he2 he3 hne23
  have c24 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e2 e4 he2 he4 hne24
  have c34 := weight_four_support_pairwise_cofacial hLx hLy v hker hw e3 e4 he3 he4 hne34
  obtain ⟨f, hf⟩ := four_pairwise_cofacial_are_face hLx hLy e1 e2 e3 e4
    hne12 hne13 hne14 hne23 hne24 hne34 hhor1 hhor2 hhor3 hhor4 c12 c13 c14 c23 c24 c34
  have hsupp : support v = olFaceBoundary f := by
    rw [hs, hf]
  have hfilter : (support v).filter (fun e => f ∈ faceSet e) = support v := by
    ext e
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).1
    · intro he
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      have hbe : e ∈ olFaceBoundary f := by
        rw [← hsupp]
        exact he
      exact (mem_faceSet).mpr hbe
  exact no_face_four hLx hLy v hker hS f (by rw [hfilter, hS])



end SlabWeightFourGeneral
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourGeneral
open SlabFaceDegree SlabFaceIntersection

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.no_weight_four_ker` with the stated hypotheses. -/
theorem no_weight_four_ker (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0) :
    olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v ≠ 4 := by
  intro hw
  exact no_weight_four_ker_aux hLx hLy v hker hw

/-- Source contract for `QecReproduction.SlabWeightFourGeneral.slab_lz2_dX_ge_five` with the stated hypotheses. -/
theorem slab_lz2_dX_ge_five (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hne : v ≠ 0)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (Matrix.transpose (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2))))) :
    5 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v := by
  have h4 := SlabXDistantFour.slab_x_distance_lower_bound_four
    (Lx:=Lx) (Ly:=Ly) (Lz:=2) hLx hLy (by decide) hne hker hnot
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v ≤ 4 := by omega
  have hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4 := by omega
  exact no_weight_four_ker hLx hLy v hker hw

end SlabWeightFourGeneral
end QecReproduction
