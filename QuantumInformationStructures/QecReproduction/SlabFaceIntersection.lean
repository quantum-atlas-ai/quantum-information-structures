module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction

/-!
# Face-boundary intersections in the open-boundary 3D slab

This file proves the local combinatorial fact needed for the general slab
weight-three exclusion: two distinct faces of the open-boundary slab share at
most one edge.

All nine face-type pairs are covered:

* the three cross-type pairs `FXY/FXZ`, `FXY/FYZ`, and `FXZ/FYZ` share at
  most one edge because they have only one possible edge type in common;
* equal-type pairs are handled directly.  Two distinct `FXY` faces can share
  one edge (adjacent horizontal faces); the same is true for adjacent `FXZ`
  or `FYZ` faces.  They cannot share two edges unless they are the same face.

The file also records the boundary membership characterizations and the
constructor/coordinate injectivity lemmas used by the case analysis.  The
final `olFaceSet_inter_card_le_one` converts the boundary statement into the
dual statement that two distinct edges have at most one common face.

This is a finite incidence statement for the slab complex.  It does not by
itself prove the general `dX >= 4` distance theorem; that still requires the
weight-three exclusion argument on top of this incidence bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace QecReproduction

namespace SlabFaceIntersection

open SlabFaceDegree

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

-- Boundary membership characterizations


/-- Source contract for `QecReproduction.SlabFaceIntersection.mem_olFXY_boundary` with the stated hypotheses. -/
lemma mem_olFXY_boundary {x : Fin Lx} {y : Fin Ly} {z : Fin Lz} {e : OLEdge Lx Ly Lz} :
    e ∈ olFaceBoundary (olFXY x y z) ↔
      e = olEX x y z ∨ e = olEY (olNextX x) y z ∨
      e = olEX x (olNextY y) z ∨ e = olEY x y z := by
  simp [olFXY, olFaceBoundary]



/-- Source contract for `QecReproduction.SlabFaceIntersection.mem_olFXZ_boundary` with the stated hypotheses. -/
lemma mem_olFXZ_boundary {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)} {e : OLEdge Lx Ly Lz} :
    e ∈ olFaceBoundary (olFXZ x y i) ↔
      e = olEX x y (olZ i) ∨ e = olEZ (olNextX x) y i ∨
      e = olEX x y (olZSucc i) ∨ e = olEZ x y i := by
  simp [olFXZ, olFaceBoundary]



/-- Source contract for `QecReproduction.SlabFaceIntersection.mem_olFYZ_boundary` with the stated hypotheses. -/
lemma mem_olFYZ_boundary {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)} {e : OLEdge Lx Ly Lz} :
    e ∈ olFaceBoundary (olFYZ x y i) ↔
      e = olEY x y (olZ i) ∨ e = olEZ x (olNextY y) i ∨
      e = olEY x y (olZSucc i) ∨ e = olEZ x y i := by
  simp [olFYZ, olFaceBoundary]



-- Constructor and coordinate injectivity

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.SlabFaceIntersection.olEX_inj` with the stated hypotheses. -/
lemma olEX_inj {x x' : Fin Lx} {y y' : Fin Ly} {z z' : Fin Lz} :
    olEX x y z = olEX x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  simp [olEX]

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.SlabFaceIntersection.olEY_inj` with the stated hypotheses. -/
lemma olEY_inj {x x' : Fin Lx} {y y' : Fin Ly} {z z' : Fin Lz} :
    olEY x y z = olEY x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  simp [olEY]

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.SlabFaceIntersection.olEZ_inj` with the stated hypotheses. -/
lemma olEZ_inj {x x' : Fin Lx} {y y' : Fin Ly} {i i' : Fin (Lz - 1)} :
    olEZ x y i = olEZ x' y' i' ↔ x = x' ∧ y = y' ∧ i = i' := by
  simp [olEZ]


/-- Source contract for `QecReproduction.SlabFaceIntersection.olZ_val` with the stated hypotheses. -/
lemma olZ_val (i : Fin (Lz - 1)) : (olZ (Lz:=Lz) i).val = i.val := rfl
/-- Source contract for `QecReproduction.SlabFaceIntersection.olZSucc_val` with the stated hypotheses. -/
lemma olZSucc_val (i : Fin (Lz - 1)) : (olZSucc (Lz:=Lz) i).val = i.val + 1 := rfl

/-- Source contract for `QecReproduction.SlabFaceIntersection.olZ_inj` with the stated hypotheses. -/
lemma olZ_inj {i i' : Fin (Lz - 1)} : olZ (Lz:=Lz) i = olZ (Lz:=Lz) i' ↔ i = i' := by
  constructor
  · intro h; exact Fin.ext (by simpa [olZ] using congrArg Fin.val h)
  · intro h; rw [h]

/-- Source contract for `QecReproduction.SlabFaceIntersection.olZSucc_inj` with the stated hypotheses. -/
lemma olZSucc_inj {i i' : Fin (Lz - 1)} : olZSucc (Lz:=Lz) i = olZSucc (Lz:=Lz) i' ↔ i = i' := by
  constructor
  · intro h; exact Fin.ext (by simpa [olZSucc] using congrArg Fin.val h)
  · intro h; rw [h]



-- Cross-type face pairs


/-- Source contract for `QecReproduction.SlabFaceIntersection.common_FXY_FXZ` with the stated hypotheses. -/
lemma common_FXY_FXZ {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    {x' : Fin Lx} {y' : Fin Ly} {i : Fin (Lz - 1)} {e : OLEdge Lx Ly Lz}
    (h1 : e ∈ olFaceBoundary (olFXY x y z))
    (h2 : e ∈ olFaceBoundary (olFXZ x' y' i)) :
    e = olEX x y z ∨ e = olEX x (olNextY y) z := by
  rw [mem_olFXY_boundary] at h1
  rw [mem_olFXZ_boundary] at h2
  rcases h1 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · simp [olEY, olEX, olEZ] at h2
  · exact Or.inr rfl
  · simp [olEY, olEX, olEZ] at h2

/-- Source contract for `QecReproduction.SlabFaceIntersection.not_both_FXY_FXZ` with the stated hypotheses. -/
lemma not_both_FXY_FXZ (hLy : 3 ≤ Ly) {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    {x' : Fin Lx} {y' : Fin Ly} {i : Fin (Lz - 1)} :
    ¬ (olEX x y z ∈ olFaceBoundary (olFXZ x' y' i) ∧
       olEX x (olNextY y) z ∈ olFaceBoundary (olFXZ x' y' i)) := by
  intro h
  have h1 : olEX x y z ∈ olFaceBoundary (olFXZ x' y' i) := h.1
  have h2 : olEX x (olNextY y) z ∈ olFaceBoundary (olFXZ x' y' i) := h.2
  rw [mem_olFXZ_boundary] at h1 h2
  simp [olEX, olEZ] at h1 h2
  rcases h1 with ⟨_, hy1, hz1⟩ | ⟨_, hy1, hz1⟩ <;>
  rcases h2 with ⟨_, hy2, hz2⟩ | ⟨_, hy2, hz2⟩
  · exact olNextY_ne hLy y (hy2.trans hy1.symm)
  · exact olZ_ne_succ i (hz1.symm.trans hz2)
  · exact olZ_ne_succ i (hz2.symm.trans hz1)
  · exact olNextY_ne hLy y (hy2.trans hy1.symm)

/-- Source contract for `QecReproduction.SlabFaceIntersection.FXY_FXZ_inter_le_one` with the stated hypotheses. -/
lemma FXY_FXZ_inter_le_one (hLy : 3 ≤ Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz)
    (x' : Fin Lx) (y' : Fin Ly) (i : Fin (Lz - 1)) :
    (olFaceBoundary (olFXY x y z) ∩
      olFaceBoundary (olFXZ x' y' i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  have hc1 := common_FXY_FXZ he1.1 he1.2
  have hc2 := common_FXY_FXZ he2.1 he2.2
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · rfl
  · exact False.elim (not_both_FXY_FXZ hLy ⟨he1.2, he2.2⟩)
  · exact False.elim (not_both_FXY_FXZ hLy ⟨he2.2, he1.2⟩)
  · rfl



/-- Source contract for `QecReproduction.SlabFaceIntersection.common_FXY_FYZ` with the stated hypotheses. -/
lemma common_FXY_FYZ {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    {x' : Fin Lx} {y' : Fin Ly} {i : Fin (Lz - 1)} {e : OLEdge Lx Ly Lz}
    (h1 : e ∈ olFaceBoundary (olFXY x y z))
    (h2 : e ∈ olFaceBoundary (olFYZ x' y' i)) :
    e = olEY x y z ∨ e = olEY (olNextX x) y z := by
  rw [mem_olFXY_boundary] at h1
  rw [mem_olFYZ_boundary] at h2
  rcases h1 with rfl | rfl | rfl | rfl
  · simp [olEY, olEX, olEZ] at h2
  · exact Or.inr rfl
  · simp [olEY, olEX, olEZ] at h2
  · exact Or.inl rfl

/-- Source contract for `QecReproduction.SlabFaceIntersection.not_both_FXY_FYZ` with the stated hypotheses. -/
lemma not_both_FXY_FYZ (hLx : 3 ≤ Lx) {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    {x' : Fin Lx} {y' : Fin Ly} {i : Fin (Lz - 1)} :
    ¬ (olEY x y z ∈ olFaceBoundary (olFYZ x' y' i) ∧
       olEY (olNextX x) y z ∈ olFaceBoundary (olFYZ x' y' i)) := by
  intro h
  have h1 : olEY x y z ∈ olFaceBoundary (olFYZ x' y' i) := h.1
  have h2 : olEY (olNextX x) y z ∈ olFaceBoundary (olFYZ x' y' i) := h.2
  rw [mem_olFYZ_boundary] at h1 h2
  simp [olEY, olEZ] at h1 h2
  rcases h1 with ⟨hx1, _, hz1⟩ | ⟨hx1, _, hz1⟩ <;>
  rcases h2 with ⟨hx2, _, hz2⟩ | ⟨hx2, _, hz2⟩
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)
  · exact olZ_ne_succ i (hz1.symm.trans hz2)
  · exact olZ_ne_succ i (hz2.symm.trans hz1)
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)

/-- Source contract for `QecReproduction.SlabFaceIntersection.FXY_FYZ_inter_le_one` with the stated hypotheses. -/
lemma FXY_FYZ_inter_le_one (hLx : 3 ≤ Lx) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz)
    (x' : Fin Lx) (y' : Fin Ly) (i : Fin (Lz - 1)) :
    (olFaceBoundary (olFXY x y z) ∩
      olFaceBoundary (olFYZ x' y' i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  have hc1 := common_FXY_FYZ he1.1 he1.2
  have hc2 := common_FXY_FYZ he2.1 he2.2
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · rfl
  · exact False.elim (not_both_FXY_FYZ hLx ⟨he1.2, he2.2⟩)
  · exact False.elim (not_both_FXY_FYZ hLx ⟨he2.2, he1.2⟩)
  · rfl

/-- Source contract for `QecReproduction.SlabFaceIntersection.common_FXZ_FYZ` with the stated hypotheses. -/
lemma common_FXZ_FYZ {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)}
    {x' : Fin Lx} {y' : Fin Ly} {i' : Fin (Lz - 1)} {e : OLEdge Lx Ly Lz}
    (h1 : e ∈ olFaceBoundary (olFXZ x y i))
    (h2 : e ∈ olFaceBoundary (olFYZ x' y' i')) :
    e = olEZ x y i ∨ e = olEZ (olNextX x) y i := by
  rw [mem_olFXZ_boundary] at h1
  rw [mem_olFYZ_boundary] at h2
  rcases h1 with rfl | rfl | rfl | rfl
  · simp [olEY, olEX, olEZ] at h2
  · exact Or.inr rfl
  · simp [olEY, olEX, olEZ] at h2
  · exact Or.inl rfl

/-- Source contract for `QecReproduction.SlabFaceIntersection.not_both_FXZ_FYZ` with the stated hypotheses. -/
lemma not_both_FXZ_FYZ (hLx : 3 ≤ Lx) {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)}
    {x' : Fin Lx} {y' : Fin Ly} {i' : Fin (Lz - 1)} :
    ¬ (olEZ x y i ∈ olFaceBoundary (olFYZ x' y' i') ∧
       olEZ (olNextX x) y i ∈ olFaceBoundary (olFYZ x' y' i')) := by
  intro h
  have h1 : olEZ x y i ∈ olFaceBoundary (olFYZ x' y' i') := h.1
  have h2 : olEZ (olNextX x) y i ∈ olFaceBoundary (olFYZ x' y' i') := h.2
  rw [mem_olFYZ_boundary] at h1 h2
  simp [olEY, olEZ] at h1 h2
  rcases h1 with ⟨hx1, _, hi1⟩ | ⟨hx1, _, hi1⟩ <;>
  rcases h2 with ⟨hx2, _, hi2⟩ | ⟨hx2, _, hi2⟩
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)
  · exact olNextX_ne hLx x (hx2.trans hx1.symm)

/-- Source contract for `QecReproduction.SlabFaceIntersection.FXZ_FYZ_inter_le_one` with the stated hypotheses. -/
lemma FXZ_FYZ_inter_le_one (hLx : 3 ≤ Lx) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1))
    (x' : Fin Lx) (y' : Fin Ly) (i' : Fin (Lz - 1)) :
    (olFaceBoundary (olFXZ x y i) ∩
      olFaceBoundary (olFYZ x' y' i')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  have hc1 := common_FXZ_FYZ he1.1 he1.2
  have hc2 := common_FXZ_FYZ he2.1 he2.2
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · rfl
  · exact False.elim (not_both_FXZ_FYZ hLx ⟨he1.2, he2.2⟩)
  · exact False.elim (not_both_FXZ_FYZ hLx ⟨he2.2, he1.2⟩)
  · rfl



-- Equal-type horizontal faces


/-- Source contract for `QecReproduction.SlabFaceIntersection.FXY_FXY_eq_of_two_common` with the stated hypotheses. -/
lemma FXY_FXY_eq_of_two_common (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) {x : Fin Lx} {y : Fin Ly} {z : Fin Lz}
    {x' : Fin Lx} {y' : Fin Ly} {z' : Fin Lz} {e1 e2 : OLEdge Lx Ly Lz}
    (h1e1 : e1 ∈ olFaceBoundary (olFXY x y z))
    (h2e1 : e1 ∈ olFaceBoundary (olFXY x' y' z'))
    (h1e2 : e2 ∈ olFaceBoundary (olFXY x y z))
    (h2e2 : e2 ∈ olFaceBoundary (olFXY x' y' z'))
    (hne : e1 ≠ e2) :
    olFXY x y z = olFXY x' y' z' := by
  rw [mem_olFXY_boundary] at h1e1 h2e1 h1e2 h2e2
  rcases h1e1 with h1 | h1 | h1 | h1 <;> subst e1 <;>
  rcases h1e2 with h2 | h2 | h2 | h2 <;> subst e2 <;>
  rcases h2e1 with k1 | k1 | k1 | k1 <;>
  rcases h2e2 with k2 | k2 | k2 | k2 <;>
  grind [olFXY, olEX, olEY,
    olNextX_nextX_ne hLx x, olNextX_nextX_ne hLx x',
    olNextY_nextY_ne hLy y, olNextY_nextY_ne hLy y']



/-- Source contract for `QecReproduction.SlabFaceIntersection.FXY_FXY_inter_le_one` with the stated hypotheses. -/
lemma FXY_FXY_inter_le_one (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz)
    (x' : Fin Lx) (y' : Fin Ly) (z' : Fin Lz)
    (hne : olFXY x y z ≠ olFXY x' y' z') :
    (olFaceBoundary (olFXY x y z) ∩
      olFaceBoundary (olFXY x' y' z')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  by_contra hne_edges
  exact hne (FXY_FXY_eq_of_two_common hLx hLy he1.1 he1.2 he2.1 he2.2 hne_edges)



-- Equal-type xz faces


/-- Source contract for `QecReproduction.SlabFaceIntersection.FXZ_FXZ_eq_of_two_common` with the stated hypotheses. -/
lemma FXZ_FXZ_eq_of_two_common (hLx : 3 ≤ Lx) {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)}
    {x' : Fin Lx} {y' : Fin Ly} {i' : Fin (Lz - 1)} {e1 e2 : OLEdge Lx Ly Lz}
    (h1e1 : e1 ∈ olFaceBoundary (olFXZ x y i))
    (h2e1 : e1 ∈ olFaceBoundary (olFXZ x' y' i'))
    (h1e2 : e2 ∈ olFaceBoundary (olFXZ x y i))
    (h2e2 : e2 ∈ olFaceBoundary (olFXZ x' y' i'))
    (hne : e1 ≠ e2) :
    olFXZ x y i = olFXZ x' y' i' := by
  rw [mem_olFXZ_boundary] at h1e1 h2e1 h1e2 h2e2
  rcases h1e1 with h1 | h1 | h1 | h1 <;> subst e1 <;>
  rcases h1e2 with h2 | h2 | h2 | h2 <;> subst e2 <;>
  rcases h2e1 with k1 | k1 | k1 | k1 <;>
  rcases h2e2 with k2 | k2 | k2 | k2 <;>
  grind [olFXZ, olEX, olEZ, olZ_inj (Lz:=Lz), olZSucc_inj (Lz:=Lz),
    olZ_val (Lz:=Lz), olZSucc_val (Lz:=Lz),
    olNextX_nextX_ne hLx x, olNextX_nextX_ne hLx x',
    olZ_ne_succ i]

/-- Source contract for `QecReproduction.SlabFaceIntersection.FXZ_FXZ_inter_le_one` with the stated hypotheses. -/
lemma FXZ_FXZ_inter_le_one (hLx : 3 ≤ Lx)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1))
    (x' : Fin Lx) (y' : Fin Ly) (i' : Fin (Lz - 1))
    (hne : olFXZ x y i ≠ olFXZ x' y' i') :
    (olFaceBoundary (olFXZ x y i) ∩
      olFaceBoundary (olFXZ x' y' i')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  by_contra hne_edges
  exact hne (FXZ_FXZ_eq_of_two_common hLx he1.1 he1.2 he2.1 he2.2 hne_edges)



-- Equal-type yz faces


/-- Source contract for `QecReproduction.SlabFaceIntersection.FYZ_FYZ_eq_of_two_common` with the stated hypotheses. -/
lemma FYZ_FYZ_eq_of_two_common (hLy : 3 ≤ Ly) {x : Fin Lx} {y : Fin Ly} {i : Fin (Lz - 1)}
    {x' : Fin Lx} {y' : Fin Ly} {i' : Fin (Lz - 1)} {e1 e2 : OLEdge Lx Ly Lz}
    (h1e1 : e1 ∈ olFaceBoundary (olFYZ x y i))
    (h2e1 : e1 ∈ olFaceBoundary (olFYZ x' y' i'))
    (h1e2 : e2 ∈ olFaceBoundary (olFYZ x y i))
    (h2e2 : e2 ∈ olFaceBoundary (olFYZ x' y' i'))
    (hne : e1 ≠ e2) :
    olFYZ x y i = olFYZ x' y' i' := by
  rw [mem_olFYZ_boundary] at h1e1 h2e1 h1e2 h2e2
  rcases h1e1 with h1 | h1 | h1 | h1 <;> subst e1 <;>
  rcases h1e2 with h2 | h2 | h2 | h2 <;> subst e2 <;>
  rcases h2e1 with k1 | k1 | k1 | k1 <;>
  rcases h2e2 with k2 | k2 | k2 | k2 <;>
  grind [olFYZ, olEY, olEZ, olZ_inj (Lz:=Lz), olZSucc_inj (Lz:=Lz),
    olZ_val (Lz:=Lz), olZSucc_val (Lz:=Lz),
    olNextY_nextY_ne hLy y, olNextY_nextY_ne hLy y',
    olZ_ne_succ i]



/-- Source contract for `QecReproduction.SlabFaceIntersection.FYZ_FYZ_inter_le_one` with the stated hypotheses. -/
lemma FYZ_FYZ_inter_le_one (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1))
    (x' : Fin Lx) (y' : Fin Ly) (i' : Fin (Lz - 1))
    (hne : olFYZ x y i ≠ olFYZ x' y' i') :
    (olFaceBoundary (olFYZ x y i) ∩
      olFaceBoundary (olFYZ x' y' i')).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  rw [Finset.mem_inter] at he1 he2
  by_contra hne_edges
  exact hne (FYZ_FYZ_eq_of_two_common hLy he1.1 he1.2 he2.1 he2.2 hne_edges)

-- The universal boundary-intersection bound

/-- Source contract for `QecReproduction.SlabFaceIntersection.olFaceBoundary_inter_card_le_one` with the stated hypotheses. -/
theorem olFaceBoundary_inter_card_le_one (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    ∀ f1 f2 : OLFace Lx Ly Lz, f1 ≠ f2 →
      (olFaceBoundary f1 ∩ olFaceBoundary f2).card ≤ 1 := by
  intro f1 f2 hne
  rcases f1 with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩ <;>
  rcases f2 with ⟨x', y', z'⟩ | ⟨x', y', i'⟩ | ⟨x', y', i'⟩
  · exact FXY_FXY_inter_le_one hLx hLy x y z x' y' z' hne
  · exact FXY_FXZ_inter_le_one hLy x y z x' y' i'
  · exact FXY_FYZ_inter_le_one hLx x y z x' y' i'
  · rw [Finset.inter_comm]
    exact FXY_FXZ_inter_le_one hLy x' y' z' x y i
  · exact FXZ_FXZ_inter_le_one hLx x y i x' y' i' hne
  · exact FXZ_FYZ_inter_le_one hLx x y i x' y' i'
  · rw [Finset.inter_comm]
    exact FXY_FYZ_inter_le_one hLx x' y' z' x y i
  · rw [Finset.inter_comm]
    exact FXZ_FYZ_inter_le_one hLx x' y' i' x y i
  · exact FYZ_FYZ_inter_le_one hLy x y i x' y' i' hne

/-- Dual form: two distinct edges have at most one common face. -/
theorem olFaceSet_inter_card_le_one (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    {e1 e2 : OLEdge Lx Ly Lz} (hne : e1 ≠ e2) :
    (faceSet e1 ∩ faceSet e2).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro f1 hf1 f2 hf2
  rw [Finset.mem_inter] at hf1 hf2
  simp only [mem_faceSet] at hf1 hf2
  by_contra hfaces
  have hsub : ({e1, e2} : Finset (OLEdge Lx Ly Lz)) ⊆
      olFaceBoundary f1 ∩ olFaceBoundary f2 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hf1.1, hf2.1⟩
    · exact Finset.mem_inter.mpr ⟨hf1.2, hf2.2⟩
  have hcard : 2 ≤ (olFaceBoundary f1 ∩ olFaceBoundary f2).card := by
    have h2 : ({e1, e2} : Finset (OLEdge Lx Ly Lz)).card = 2 := by
      simp [hne]
    have := Finset.card_le_card hsub
    simpa [h2] using this
  have hle := olFaceBoundary_inter_card_le_one hLx hLy f1 f2 hfaces
  omega

end SlabFaceIntersection

end QecReproduction
