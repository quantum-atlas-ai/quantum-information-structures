module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.Css3DOpenGeneralLz

/-!
# Explicit X-type band for the general open-boundary slab

This file defines a vertical strip of horizontal edges, proves its weight and
its commutation with every Z face (`olHz.mulVec xBandVec = 0`), constructs an
explicit Z loop, and proves the loop is in `ker(Hx)` with odd intersection with
the band.  The resulting theorem `olXBand_not_stabilizer` shows the band is not
in the row space of `Hx`.  The file also proves the symmetric weight-three
lower bound `slab_distance_lower_bound_three` for `Lx,Ly >= 3`, `Lz >= 2`
using separating faces.  This is not an exact-distance theorem: the exact C1
distance remains finite MILP evidence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace QecReproduction

open Matrix
open Classical
attribute [local instance] Classical.propDecidable

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Vertical X band: if `Lx < Ly`, take all y-edges at `y=0`; otherwise take
all x-edges at `x=0`. -/
def olXBand : Finset (OLEdge Lx Ly Lz) :=
  if _h : Lx < Ly then
    (Finset.univ : Finset (Fin Lx × Fin Lz)).image
      (fun p => olEY p.1 (0 : Fin Ly) p.2)
  else
    (Finset.univ : Finset (Fin Ly × Fin Lz)).image
      (fun p => olEX (0 : Fin Lx) p.1 p.2)

def olXBandVec : OLEdge Lx Ly Lz -> ZMod 2 :=
  fun e => if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then 1 else 0

/-- The band has exactly `Lz * min Lx Ly` edges. -/
lemma olXBand_card :
    (olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).card = Lz * min Lx Ly := by
  classical
  unfold olXBand
  split_ifs with h
  · rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod, Fintype.card_fin]
      have hmin : min Lx Ly = Lx := Nat.min_eq_left (le_of_lt h)
      rw [hmin]
      ring
    · intro a b hab
      have h' : a = b := by
        simp [olEY] at hab
        exact Prod.ext hab.1 hab.2
      exact h'
  · rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod, Fintype.card_fin]
      have hmin : min Lx Ly = Ly := by
        exact Nat.min_eq_right (le_of_not_gt h)
      rw [hmin]
      ring
    · intro a b hab
      simpa [olEX] using hab


/-- Source contract for `QecReproduction.mem_xBand_ey` with the stated hypotheses. -/
lemma mem_xBand_ey {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEY x y z ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔ y = 0 := by
  simp [olXBand, hxy, olEY, Finset.mem_image, eq_comm]

/-- Source contract for `QecReproduction.mem_xBand_ex` with the stated hypotheses. -/
lemma mem_xBand_ex {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEX x y z ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔ x = 0 := by
  simp [olXBand, hxy, olEX, Finset.mem_image, eq_comm]

/-- Source contract for `QecReproduction.mem_xBand_ex_not_y` with the stated hypotheses. -/
lemma mem_xBand_ex_not_y {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEX x y z ∉ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
  simp [olXBand, hxy, olEX, Finset.mem_image]
  intro a b h
  cases h

/-- Source contract for `QecReproduction.mem_xBand_ez_not_y` with the stated hypotheses. -/
lemma mem_xBand_ez_not_y {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    olEZ x y i ∉ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
  simp [olXBand, hxy, olEZ, Finset.mem_image]
  intro a b h
  cases h

/-- Source contract for `QecReproduction.mem_xBand_ey_not_x` with the stated hypotheses. -/
lemma mem_xBand_ey_not_x {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEY x y z ∉ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
  simp [olXBand, hxy, olEY, Finset.mem_image]
  intro a b h
  cases h

/-- Source contract for `QecReproduction.mem_xBand_ez_not_x` with the stated hypotheses. -/
lemma mem_xBand_ez_not_x {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    olEZ x y i ∉ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
  simp [olXBand, hxy, olEZ, Finset.mem_image]
  intro a b h
  cases h

/-! The explicit separator proves the non-stabilizer step in Lean.  This does
not prove a distance lower bound; C1's general distance remains finite MILP
evidence. -/

/-- Source contract for `QecReproduction.mem_xBand_iff_y` with the stated hypotheses. -/
lemma mem_xBand_iff_y {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (e : OLEdge Lx Ly Lz) :
    e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔
      ∃ x : Fin Lx, ∃ z : Fin Lz, e = olEY x (0 : Fin Ly) z := by
  simp [olXBand, hxy, Finset.mem_image, eq_comm]

/-- Source contract for `QecReproduction.mem_xBand_iff_x` with the stated hypotheses. -/
lemma mem_xBand_iff_x {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (e : OLEdge Lx Ly Lz) :
    e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔
      ∃ y : Fin Ly, ∃ z : Fin Lz, e = olEX (0 : Fin Lx) y z := by
  simp [olXBand, hxy, Finset.mem_image, eq_comm]

/-- Source contract for `QecReproduction.card_xy_y_ne` with the stated hypotheses. -/
lemma card_xy_y_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) (hy : y ≠ 0) :
    (((olFaceBoundary (olFXY x y z)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXY, mem_xBand_iff_y hxy, hy, Finset.filter_insert,
    olEX, olEY]

/-- Source contract for `QecReproduction.card_xz_y` with the stated hypotheses. -/
lemma card_xz_y {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFXZ x y i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXZ, mem_xBand_iff_y hxy, Finset.filter_insert,
    olEX, olEY, olEZ]

/-- Source contract for `QecReproduction.card_yz_y0` with the stated hypotheses. -/
lemma card_yz_y0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFYZ x (0 : Fin Ly) i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFYZ, mem_xBand_iff_y hxy, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY, olEZ]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton, olZ_ne_succ]
  · simp [Finset.mem_filter, Finset.mem_singleton, olZ_ne_succ]

/-- Source contract for `QecReproduction.card_yz_y_ne` with the stated hypotheses. -/
lemma card_yz_y_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (hy : y ≠ 0) :
    (((olFaceBoundary (olFYZ x y i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFYZ, mem_xBand_iff_y hxy, hy, Finset.filter_insert,
    olEX, olEY, olEZ]

/-- Source contract for `QecReproduction.card_xy_x0` with the stated hypotheses. -/
lemma card_xy_x0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLy : 3 ≤ Ly) (hxy : ¬ Lx < Ly) (y : Fin Ly) (z : Fin Lz) :
    (((olFaceBoundary (olFXY (0 : Fin Lx) y z)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXY, mem_xBand_iff_x hxy, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · have hy : y ≠ olNextY y := fun h => olNextY_ne hLy y h.symm
    simp [Finset.mem_filter, Finset.mem_singleton, hy]

/-- Source contract for `QecReproduction.card_xy_x_ne` with the stated hypotheses. -/
lemma card_xy_x_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) (hx : x ≠ 0) :
    (((olFaceBoundary (olFXY x y z)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXY, mem_xBand_iff_x hxy, hx, Finset.filter_insert,
    olEX, olEY]

/-- Source contract for `QecReproduction.card_xz_x0` with the stated hypotheses. -/
lemma card_xz_x0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFXZ (0 : Fin Lx) y i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXZ, mem_xBand_iff_x hxy, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY, olEZ]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · simp [Finset.mem_filter, Finset.mem_singleton, olZ_ne_succ]

/-- Source contract for `QecReproduction.card_xz_x_ne` with the stated hypotheses. -/
lemma card_xz_x_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (hx : x ≠ 0) :
    (((olFaceBoundary (olFXZ x y i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXZ, mem_xBand_iff_x hxy, hx, Finset.filter_insert,
    olEX, olEZ]

/-- Source contract for `QecReproduction.card_yz_x` with the stated hypotheses. -/
lemma card_yz_x {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hxy : ¬ Lx < Ly) (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFYZ x y i)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFYZ, mem_xBand_iff_x hxy, Finset.filter_insert,
    olEX, olEY, olEZ]

/-- Source contract for `QecReproduction.card_xy_y0` with the stated hypotheses. -/
lemma card_xy_y0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hxy : Lx < Ly) (x : Fin Lx) (z : Fin Lz) :
    (((olFaceBoundary (olFXY x (0 : Fin Ly) z)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXY, mem_xBand_iff_y hxy, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · simp [Finset.mem_filter, Finset.mem_singleton, olNextX_ne hLx]

/-- Source contract for `QecReproduction.olXBand_face_even` with the stated hypotheses. -/
lemma olXBand_face_even {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (f : OLFace Lx Ly Lz) :
    ((olFaceBoundary f).filter (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0 ∨
      ((olFaceBoundary f).filter (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2 := by
  classical
  by_cases hxy : Lx < Ly
  · rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
    · by_cases hy : y = 0
      · subst y
        right
        exact card_xy_y0 hLx hxy x z
      · left
        exact card_xy_y_ne hxy x y z hy
    · left
      exact card_xz_y hxy x y i
    · by_cases hy : y = 0
      · subst y
        right
        exact card_yz_y0 hxy x i
      · left
        exact card_yz_y_ne hxy x y i hy
  · rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
    · by_cases hx : x = 0
      · subst x
        right
        exact card_xy_x0 hLy hxy y z
      · left
        exact card_xy_x_ne hxy x y z hx
    · by_cases hx : x = 0
      · subst x
        right
        exact card_xz_x0 hxy y i
      · left
        exact card_xz_x_ne hxy x y i hx
    · left
      exact card_yz_x hxy x y i


/-- Source contract for `QecReproduction.olHz_mul_xBand_entry` with the stated hypotheses. -/
lemma olHz_mul_xBand_entry {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (f : OLFace Lx Ly Lz) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) f = 0 := by
  classical
  change (∑ e, olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e *
    olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e) = 0
  have hprod : ∀ e,
      olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e *
        olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e =
      (if e ∈ olFaceBoundary f ∧ e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
        then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : e ∈ olFaceBoundary f <;>
      by_cases h2 : e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) <;>
      simp [olHz, olXBandVec, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if e ∈ olFaceBoundary f ∧ e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
      then 1 else 0
  change (∑ e, F e) = 0
  have hsub : (∑ e ∈ olFaceBoundary f, F e) = ∑ e, F e := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp
    · intro x hx hxb
      simp [F, hxb]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olFaceBoundary f,
        (if e ∈ olFaceBoundary f ∧ e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
          then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olFaceBoundary f,
        @ite (ZMod 2) (e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
          (Classical.propDecidable _) 1 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olFaceBoundary f,
        @ite (ZMod 2) (e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
          (Classical.propDecidable _) 1 0) =
      ((@Finset.filter (OLEdge Lx Ly Lz)
        (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
        (fun e => Classical.propDecidable (e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)))
        (olFaceBoundary f)).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) (olFaceBoundary f)
  rw [hcard]
  rcases olXBand_face_even hLx hLy f with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Source contract for `QecReproduction.olHz_mul_xBand` with the stated hypotheses. -/
lemma olHz_mul_xBand {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 0 := by
  funext f
  exact olHz_mul_xBand_entry hLx hLy f



def olPrevY (y : Fin Ly) : Fin Ly :=
  ⟨if y.val = 0 then Ly - 1 else y.val - 1, by
    split_ifs with h
    · have hpos : 0 < Ly := Nat.pos_of_neZero Ly
      omega
    · have hlt : y.val < Ly := y.isLt
      omega⟩

/-- Source contract for `QecReproduction.olNextY_prevY` with the stated hypotheses. -/
lemma olNextY_prevY (hLy : 3 ≤ Ly) (y : Fin Ly) :
    olNextY (olPrevY y) = y := by
  ext
  unfold olNextY olPrevY
  simp only
  by_cases hy : y.val = 0
  · rw [ite_eq_left hy]
    have hpos : 0 < Ly := Nat.pos_of_neZero Ly
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact hy.symm
  · rw [ite_eq_right hy]
    have hlt : y.val < Ly := y.isLt
    have hpos : 1 ≤ y.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hy)
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt]

/-- Source contract for `QecReproduction.olPrevY_nextY` with the stated hypotheses. -/
lemma olPrevY_nextY (hLy : 3 ≤ Ly) (y : Fin Ly) :
    olPrevY (olNextY y) = y := by
  ext
  unfold olPrevY olNextY
  simp only
  by_cases hlt : y.val + 1 < Ly
  · rw [Nat.mod_eq_of_lt hlt]
    have hne : y.val + 1 ≠ 0 := by omega
    rw [ite_eq_right hne]
    omega
  · have hy : y.val = Ly - 1 := by omega
    have hmod : (y.val + 1) % Ly = 0 := by
      rw [hy]
      have hpos : 0 < Ly := Nat.pos_of_neZero Ly
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod]
    rw [ite_eq_left rfl]
    omega

/-- Source contract for `QecReproduction.olPrevY_ne` with the stated hypotheses. -/
lemma olPrevY_ne (hLy : 3 ≤ Ly) (y : Fin Ly) : olPrevY y ≠ y := by
  intro h
  have h1 : olNextY y = y := by
    calc
      olNextY y = olNextY (olPrevY y) := by rw [h]
      _ = y := olNextY_prevY hLy y
  exact olNextY_ne hLy y h1

def olYCycle (x0 : Fin Lx) (z0 : Fin Lz) : Finset (OLEdge Lx Ly Lz) :=
  (Finset.univ : Finset (Fin Ly)).image (fun y => olEY x0 y z0)

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olYCycle_card` with the stated hypotheses. -/
lemma olYCycle_card (x0 : Fin Lx) (z0 : Fin Lz) :
    (olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0).card = Ly := by
  rw [olYCycle, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simpa [olEY] using hab

/-- Source contract for `QecReproduction.olYCycle_vertex_card` with the stated hypotheses. -/
lemma olYCycle_vertex_card (hLy : 3 ≤ Ly) (x0 : Fin Lx) (z0 : Fin Lz) (v : OLVertex Lx Ly Lz) :
    ((olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0).filter
      (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0).filter
      (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  classical
  rcases v with ⟨vx, vy, vz⟩
  by_cases hx : vx = x0
  · subst vx
    by_cases hz : vz = z0
    · subst vz
      right
      rw [olYCycle, Finset.filter_image]
      have hfilter :
          ((Finset.univ : Finset (Fin Ly)).filter
            (fun y => (x0, vy, z0) ∈ olEdgeSupport (olEY x0 y z0))) =
          ({vy, olPrevY vy} : Finset (Fin Ly)) := by
        ext y
        simp [olEdgeSupport, olEY, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact h.symm
          · right
            have := congrArg olPrevY h
            simpa [olPrevY_nextY hLy y] using this.symm
        · rintro (h | h)
          · left; exact h.symm
          · right
            rw [h, olNextY_prevY hLy vy]
      rw [hfilter]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_pair (Ne.symm (olPrevY_ne hLy vy))
      · intro a b hab
        simpa [olEY] using hab
    · left
      rw [olYCycle, Finset.filter_image]
      have hfilter :
          ((Finset.univ : Finset (Fin Ly)).filter
            (fun y => (x0, vy, vz) ∈ olEdgeSupport (olEY x0 y z0))) = ∅ := by
        ext y
        simp [olEdgeSupport, olEY, hz]
      rw [hfilter]
      simp
  · left
    rw [olYCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Ly)).filter
          (fun y => (vx, vy, vz) ∈ olEdgeSupport (olEY x0 y z0))) = ∅ := by
      ext y
      simp [olEdgeSupport, olEY, hx]
    rw [hfilter]
    simp

/-- Source contract for `QecReproduction.olYCycle_kernel` with the stated hypotheses. -/
lemma olYCycle_kernel (hLy : 3 ≤ Ly) (x0 : Fin Lx) (z0 : Fin Lz) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (fun e => if e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0 then 1 else 0) = 0 := by
  classical
  funext v
  change (∑ e, olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v e *
    (if e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0 then (1 : ZMod 2) else 0)) = 0
  have hprod : ∀ e,
      olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v e *
        (if e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0 then (1 : ZMod 2) else 0) =
      (if v ∈ olEdgeSupport e ∧ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0
        then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : v ∈ olEdgeSupport e <;>
      by_cases h2 : e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0 <;>
      simp [olHx, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if v ∈ olEdgeSupport e ∧ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0
      then 1 else 0
  change (∑ e, F e) = 0
  have hsub : (∑ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0, F e) = ∑ e, F e := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp
    · intro x hx hxb
      simp [F, hxb]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0,
        (if v ∈ olEdgeSupport e ∧ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0
          then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) =
      (((olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0).filter
        (fun e => v ∈ olEdgeSupport e)).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => v ∈ olEdgeSupport e) (olYCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x0 z0)
  rw [hcard]
  rcases olYCycle_vertex_card hLy x0 z0 v with h | h
  · rw [h]; decide
  · rw [h]; decide

def olPrevX (x : Fin Lx) : Fin Lx :=
  ⟨if x.val = 0 then Lx - 1 else x.val - 1, by
    split_ifs with h
    · have hpos : 0 < Lx := Nat.pos_of_neZero Lx
      omega
    · have hlt : x.val < Lx := x.isLt
      omega⟩

/-- Source contract for `QecReproduction.olNextX_prevX` with the stated hypotheses. -/
lemma olNextX_prevX (hLx : 3 ≤ Lx) (x : Fin Lx) :
    olNextX (olPrevX x) = x := by
  ext
  unfold olNextX olPrevX
  simp only
  by_cases hx : x.val = 0
  · rw [ite_eq_left hx]
    have hpos : 0 < Lx := Nat.pos_of_neZero Lx
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact hx.symm
  · rw [ite_eq_right hx]
    have hlt : x.val < Lx := x.isLt
    have hpos : 1 ≤ x.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx)
    rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt]

/-- Source contract for `QecReproduction.olPrevX_nextX` with the stated hypotheses. -/
lemma olPrevX_nextX (hLx : 3 ≤ Lx) (x : Fin Lx) :
    olPrevX (olNextX x) = x := by
  ext
  unfold olPrevX olNextX
  simp only
  by_cases hlt : x.val + 1 < Lx
  · rw [Nat.mod_eq_of_lt hlt]
    have hne : x.val + 1 ≠ 0 := by omega
    rw [ite_eq_right hne]
    omega
  · have hx : x.val = Lx - 1 := by omega
    have hmod : (x.val + 1) % Lx = 0 := by
      rw [hx]
      have hpos : 0 < Lx := Nat.pos_of_neZero Lx
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod]
    rw [ite_eq_left rfl]
    omega

/-- Source contract for `QecReproduction.olPrevX_ne` with the stated hypotheses. -/
lemma olPrevX_ne (hLx : 3 ≤ Lx) (x : Fin Lx) : olPrevX x ≠ x := by
  intro h
  have h1 : olNextX x = x := by
    calc
      olNextX x = olNextX (olPrevX x) := by rw [h]
      _ = x := olNextX_prevX hLx x
  exact olNextX_ne hLx x h1

def olXCycle (y0 : Fin Ly) (z0 : Fin Lz) : Finset (OLEdge Lx Ly Lz) :=
  (Finset.univ : Finset (Fin Lx)).image (fun x => olEX x y0 z0)

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olXCycle_card` with the stated hypotheses. -/
lemma olXCycle_card (y0 : Fin Ly) (z0 : Fin Lz) :
    (olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0).card = Lx := by
  rw [olXCycle, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simpa [olEX] using hab

/-- Source contract for `QecReproduction.olXCycle_vertex_card` with the stated hypotheses. -/
lemma olXCycle_vertex_card (hLx : 3 ≤ Lx) (y0 : Fin Ly) (z0 : Fin Lz)
    (v : OLVertex Lx Ly Lz) :
    ((olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0).filter
      (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0).filter
      (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  classical
  rcases v with ⟨vx, vy, vz⟩
  by_cases hy : vy = y0
  · subst vy
    by_cases hz : vz = z0
    · subst vz
      right
      rw [olXCycle, Finset.filter_image]
      have hfilter :
          ((Finset.univ : Finset (Fin Lx)).filter
            (fun x => (vx, y0, z0) ∈ olEdgeSupport (olEX x y0 z0))) =
          ({vx, olPrevX vx} : Finset (Fin Lx)) := by
        ext x
        simp [olEdgeSupport, olEX, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact h.symm
          · right
            have := congrArg olPrevX h
            simpa [olPrevX_nextX hLx x] using this.symm
        · rintro (h | h)
          · left; exact h.symm
          · right
            rw [h, olNextX_prevX hLx vx]
      rw [hfilter]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_pair (Ne.symm (olPrevX_ne hLx vx))
      · intro a b hab
        simpa [olEX] using hab
    · left
      rw [olXCycle, Finset.filter_image]
      have hfilter :
          ((Finset.univ : Finset (Fin Lx)).filter
            (fun x => (vx, y0, vz) ∈ olEdgeSupport (olEX x y0 z0))) = ∅ := by
        ext x
        simp [olEdgeSupport, olEX, hz]
      rw [hfilter]
      simp
  · left
    rw [olXCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Lx)).filter
          (fun x => (vx, vy, vz) ∈ olEdgeSupport (olEX x y0 z0))) = ∅ := by
      ext x
      simp [olEdgeSupport, olEX, hy]
    rw [hfilter]
    simp

/-- Source contract for `QecReproduction.olXCycle_kernel` with the stated hypotheses. -/
lemma olXCycle_kernel (hLx : 3 ≤ Lx) (y0 : Fin Ly) (z0 : Fin Lz) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (fun e => if e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0 then 1 else 0) = 0 := by
  classical
  funext v
  change (∑ e, olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v e *
    (if e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0 then (1 : ZMod 2) else 0)) = 0
  have hprod : ∀ e,
      olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v e *
        (if e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0 then (1 : ZMod 2) else 0) =
      (if v ∈ olEdgeSupport e ∧ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0
        then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : v ∈ olEdgeSupport e <;>
      by_cases h2 : e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0 <;>
      simp [olHx, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if v ∈ olEdgeSupport e ∧ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0
      then 1 else 0
  change (∑ e, F e) = 0
  have hsub : (∑ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0, F e) = ∑ e, F e := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp
    · intro x hx hxb
      simp [F, hxb]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0,
        (if v ∈ olEdgeSupport e ∧ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0
          then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) =
      (((olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0).filter
        (fun e => v ∈ olEdgeSupport e)).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => v ∈ olEdgeSupport e) (olXCycle (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) y0 z0)
  rw [hcard]
  rcases olXCycle_vertex_card hLx y0 z0 v with h | h
  · rw [h]; decide
  · rw [h]; decide

def olZSeparatorLoop [NeZero Lz] : Finset (OLEdge Lx Ly Lz) :=
  if Lx < Ly then olYCycle (0 : Fin Lx) (0 : Fin Lz)
  else olXCycle (0 : Fin Ly) (0 : Fin Lz)

def olZSeparatorVec [NeZero Lz] : OLEdge Lx Ly Lz -> ZMod 2 :=
  fun e => if e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then 1 else 0

/-- Source contract for `QecReproduction.olZSeparator_kernel` with the stated hypotheses. -/
lemma olZSeparator_kernel [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olZSeparatorVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 0 := by
  classical
  by_cases hxy : Lx < Ly
  · unfold olZSeparatorVec
    rw [olZSeparatorLoop, ite_eq_left hxy]
    exact olYCycle_kernel hLy (0 : Fin Lx) (0 : Fin Lz)
  · unfold olZSeparatorVec
    rw [olZSeparatorLoop, ite_eq_right hxy]
    exact olXCycle_kernel hLx (0 : Fin Ly) (0 : Fin Lz)

/-- Source contract for `QecReproduction.olZSeparator_inter_xBand_card` with the stated hypotheses. -/
lemma olZSeparator_inter_xBand_card [NeZero Lz] :
    ((olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).filter
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 1 := by
  classical
  by_cases hxy : Lx < Ly
  · rw [olZSeparatorLoop, ite_eq_left hxy, olYCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Ly)).filter
          (fun y => olEY (0 : Fin Lx) y (0 : Fin Lz) ∈
            olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact mem_xBand_ey hxy (0 : Fin Lx) y (0 : Fin Lz)
    rw [hfilter, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simpa [olEY] using hab
  · rw [olZSeparatorLoop, ite_eq_right hxy, olXCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Lx)).filter
          (fun x => olEX x (0 : Fin Ly) (0 : Fin Lz) ∈
            olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact mem_xBand_ex hxy x (0 : Fin Ly) (0 : Fin Lz)
    rw [hfilter, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simpa [olEX] using hab

/-- Source contract for `QecReproduction.olDot_eq_zero_of_mem_range_transpose` with the stated hypotheses. -/
lemma olDot_eq_zero_of_mem_range_transpose {α β : Type*}
    [Fintype α] [Fintype β] [_decidableEqβ : DecidableEq β]
    (M : Matrix α β (ZMod 2)) {x y : β → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin Mᵀ)) (hy : M.mulVec y = 0) :
    dotProduct x y = 0 := by
  obtain ⟨v, hv⟩ := hx
  rw [← hv]
  change (Mᵀ.mulVec v) ⬝ᵥ y = 0
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hy]
  simp

/-- Source contract for `QecReproduction.filter_xBand_decidable_eq` with the stated hypotheses. -/
lemma filter_xBand_decidable_eq [DecidableEq (OLEdge Lx Ly Lz)]
    (s : Finset (OLEdge Lx Ly Lz)) :
    @Finset.filter (OLEdge Lx Ly Lz) (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (fun _ => Classical.propDecidable _) s =
    @Finset.filter (OLEdge Lx Ly Lz) (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (fun e => Finset.decidableMem e (olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))) s :=
  Finset.filter_congr_decidable s _ _

/-- Source contract for `QecReproduction.olDot_xBand_zSeparator` with the stated hypotheses. -/
lemma olDot_xBand_zSeparator [NeZero Lz] :
    dotProduct (olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olZSeparatorVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 1 := by
  classical
  rw [dotProduct]
  have hprod : ∀ e,
      olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e *
        olZSeparatorVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e =
      (if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
        e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
        then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) <;>
      by_cases h2 : e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) <;>
      simp [olXBandVec, olZSeparatorVec, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
      e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then 1 else 0
  change (∑ e, F e) = 1
  have hsub : (∑ e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz), F e) = ∑ e, F e := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp
    · intro x hx hxb
      simp [F, hxb]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        (if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
          e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
          then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  let : DecidablePred
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) :=
    fun e => Finset.decidableMem e (olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
  have hcard :
      (∑ e ∈ olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        if e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) =
      (((olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).filter
        (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => e ∈ olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olZSeparatorLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
  rw [hcard]
  have h := olZSeparator_inter_xBand_card (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
  rw [filter_xBand_decidable_eq] at h
  rw [h]
  decide

/-- Source contract for `QecReproduction.olXBand_not_stabilizer` with the stated hypotheses. -/
lemma olXBand_not_stabilizer [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∉
      LinearMap.range (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) := by
  intro hx
  have hzero := olDot_eq_zero_of_mem_range_transpose
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) hx (olZSeparator_kernel hLx hLy)
  rw [olDot_xBand_zSeparator] at hzero
  norm_num at hzero


/-- Hamming weight of an edge-support vector. -/
def olBitWeight {Lx Ly Lz : Nat} (x : OLEdge Lx Ly Lz -> ZMod 2) : Nat :=
  (Finset.univ.filter (fun e => x e ≠ 0)).card

/-- Source contract for `QecReproduction.ol_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma ol_zmod_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  rcases hv with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp h0
  · right
    exact (ZMod.val_eq_one (by norm_num) a).mp h1

/-- Source contract for `QecReproduction.olEdge_mem_face` with the stated hypotheses. -/
lemma olEdge_mem_face {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (e : OLEdge Lx Ly Lz) :
    ∃ f : OLFace Lx Ly Lz, e ∈ olFaceBoundary f := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · exact ⟨olFXY x y z, by simp [olFXY, olFaceBoundary, olEX, olEY]⟩
  · exact ⟨olFXY x y z, by simp [olFXY, olFaceBoundary, olEX, olEY]⟩
  · exact ⟨olFXZ x y i, by simp [olFXZ, olFaceBoundary, olEX, olEY, olEZ]⟩

/-- Source contract for `QecReproduction.olHz_mulVec_single` with the stated hypotheses. -/
lemma olHz_mulVec_single {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : OLEdge Lx Ly Lz -> ZMod 2) (e : OLEdge Lx Ly Lz)
    (hxe : x e = 1) (hother : ∀ e' : OLEdge Lx Ly Lz, e' ≠ e -> x e' = 0)
    (f : OLFace Lx Ly Lz) (hf : e ∈ olFaceBoundary f) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x f = 1 := by
  classical
  rw [show (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x f =
      ∑ e', olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e' * x e' by
    simp [Matrix.mulVec, dotProduct, olHz]]
  rw [Finset.sum_eq_single e]
  · simp [olHz, hf, hxe]
  · intro e' _ hne
    simp [olHz, hother e' hne]
  · intro hnot
    exact False.elim (hnot (by simp [hf]))

/-- Source contract for `QecReproduction.olXLogical_weight_ge_two` with the stated hypotheses. -/
theorem olXLogical_weight_ge_two {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hne : x ≠ 0) :
    2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
  classical
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x ≤ 1 := by omega
  have hpos : 0 < olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
    by_contra hzero
    have hzero' : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 0 := by omega
    have hsupp : (Finset.univ.filter (fun e => x e ≠ 0)).card = 0 := by
      simpa [olBitWeight] using hzero'
    have hxall : ∀ e, x e = 0 := by
      intro e
      by_contra he
      have hmem : e ∈ Finset.univ.filter (fun e => x e ≠ 0) := by simp [he]
      have : (Finset.univ.filter (fun e => x e ≠ 0)).card ≠ 0 := by
        exact Finset.card_ne_zero.mpr ⟨e, hmem⟩
      exact this hsupp
    exact hne (funext hxall)
  have hone : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 1 := by omega
  let s : Finset (OLEdge Lx Ly Lz) :=
    Finset.univ.filter (fun e => x e ≠ 0)
  have hcard : s.card = 1 := by
    dsimp [s]
    exact hone
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hxe0 : x e ≠ 0 := by
    have hmem : e ∈ s := by rw [he]; simp
    simpa [s] using hmem
  have hxe : x e = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e) with h0 | h1
    · exact False.elim (hxe0 h0)
    · exact h1
  have hother : ∀ e' : OLEdge Lx Ly Lz, e' ≠ e -> x e' = 0 := by
    intro e' hne'
    by_contra hx0
    have hmem : e' ∈ s := by
      change e' ∈ Finset.univ.filter (fun e => x e ≠ 0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx0
    have : e' ∈ ({e} : Finset (OLEdge Lx Ly Lz)) := by
      rw [← he]
      exact hmem
    exact hne' (by simpa using this)
  rcases olEdge_mem_face e with ⟨f, hf⟩
  have hrow := olHz_mulVec_single x e hxe hother f hf
  have hzero := congrFun hx f
  rw [hrow] at hzero
  norm_num at hzero

/-- Source contract for `QecReproduction.olHx_mulVec_single` with the stated hypotheses. -/
lemma olHx_mulVec_single {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : OLEdge Lx Ly Lz -> ZMod 2) (e : OLEdge Lx Ly Lz)
    (hxe : x e = 1) (hother : ∀ e' : OLEdge Lx Ly Lz, e' ≠ e -> x e' = 0)
    (v : OLVertex Lx Ly Lz) (hv : v ∈ olEdgeSupport e) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x v = 1 := by
  classical
  rw [show (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x v =
      ∑ e', olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v e' * x e' by
    simp [Matrix.mulVec, dotProduct, olHx]]
  rw [Finset.sum_eq_single e]
  · simp [olHx, hv, hxe]
  · intro e' _ hne
    simp [olHx, hother e' hne]
  · intro hnot
    exact False.elim (hnot (by simp [hv]))

/-- Source contract for `QecReproduction.olEdgeSupport_nonempty` with the stated hypotheses. -/
lemma olEdgeSupport_nonempty (e : OLEdge Lx Ly Lz) :
    ∃ v : OLVertex Lx Ly Lz, v ∈ olEdgeSupport e := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · exact ⟨(x, y, z), by simp [olEdgeSupport]⟩
  · exact ⟨(x, y, z), by simp [olEdgeSupport]⟩
  · exact ⟨(x, y, olZ i), by simp [olEdgeSupport]⟩

/-- Source contract for `QecReproduction.olZLogical_weight_ge_two` with the stated hypotheses. -/
theorem olZLogical_weight_ge_two {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hne : x ≠ 0) :
    2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
  classical
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x ≤ 1 := by omega
  have hpos : 0 < olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
    by_contra hzero
    have hzero' : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 0 := by omega
    have hsupp : (Finset.univ.filter (fun e => x e ≠ 0)).card = 0 := by
      simpa [olBitWeight] using hzero'
    have hxall : ∀ e, x e = 0 := by
      intro e
      by_contra he
      have hmem : e ∈ Finset.univ.filter (fun e => x e ≠ 0) := by simp [he]
      have : (Finset.univ.filter (fun e => x e ≠ 0)).card ≠ 0 := by
        exact Finset.card_ne_zero.mpr ⟨e, hmem⟩
      exact this hsupp
    exact hne (funext hxall)
  have hone : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 1 := by omega
  let s : Finset (OLEdge Lx Ly Lz) :=
    Finset.univ.filter (fun e => x e ≠ 0)
  have hcard : s.card = 1 := by
    dsimp [s]
    exact hone
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hxe0 : x e ≠ 0 := by
    have hmem : e ∈ s := by rw [he]; simp
    simpa [s] using hmem
  have hxe : x e = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e) with h0 | h1
    · exact False.elim (hxe0 h0)
    · exact h1
  have hother : ∀ e' : OLEdge Lx Ly Lz, e' ≠ e -> x e' = 0 := by
    intro e' hne'
    by_contra hx0
    have hmem : e' ∈ s := by
      change e' ∈ Finset.univ.filter (fun e => x e ≠ 0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx0
    have : e' ∈ ({e} : Finset (OLEdge Lx Ly Lz)) := by
      rw [← he]
      exact hmem
    exact hne' (by simpa using this)
  rcases olEdgeSupport_nonempty e with ⟨v, hv⟩
  have hrow := olHx_mulVec_single x e hxe hother v hv
  have hzero := congrFun hx v
  rw [hrow] at hzero
  norm_num at hzero

/-! C1 strong lower-bound attempt (not proved).

The verified theorem above gives the weak bound `bitWeight x ≥ 2`.  A proof of
`bitWeight x ≥ Lz * min Lx Ly` for every nonzero `x ∈ ker(Hz)` would need at
least the following additional lemmas:

1. a layer/slice decomposition: from `x ∈ ker(Hz)` and `x ∉ rowspace(Hx)`,
   obtain a nontrivial two-dimensional slice (or a family of slices) whose
   support cannot be removed by adding X stabilizers;
2. a 2D torus cycle lower bound: every nonzero cycle in an `Lx × Ly` torus
   has Hamming weight at least `min Lx Ly`;
3. a counting lemma showing that the `Lz` layer contributions are disjoint
   and add to the full edge weight.

The present file proves the construction upper bound, its non-stabilizer
property, and the weak lower bound; it does not assert C1's general distance
formula.  The finite MILP data remain finite evidence only. -/


/-- Minimal Z-type loop: an x-cycle at `y=0,z=0` when `Lx ≤ Ly`, otherwise
a y-cycle at `x=0,z=0`.  Its weight is `min Lx Ly`. -/
def olZLoop [NeZero Lz] : Finset (OLEdge Lx Ly Lz) :=
  if Lx ≤ Ly then olXCycle (0 : Fin Ly) (0 : Fin Lz)
  else olYCycle (0 : Fin Lx) (0 : Fin Lz)

def olZLoopVec [NeZero Lz] : OLEdge Lx Ly Lz -> ZMod 2 :=
  fun e => if e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then 1 else 0

/-- Source contract for `QecReproduction.olZLoop_card` with the stated hypotheses. -/
lemma olZLoop_card [NeZero Lz] :
    (olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).card = min Lx Ly := by
  unfold olZLoop
  by_cases h : Lx ≤ Ly
  · rw [ite_eq_left h, olXCycle_card]
    exact (Nat.min_eq_left h).symm
  · rw [ite_eq_right h, olYCycle_card]
    exact (Nat.min_eq_right (le_of_lt (Nat.lt_of_not_ge h))).symm

/-- Source contract for `QecReproduction.olZLoop_weight` with the stated hypotheses. -/
lemma olZLoop_weight [NeZero Lz] :
    olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
      (olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = min Lx Ly := by
  have hsupp : (Finset.univ.filter
      (fun e => olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e ≠ 0)) =
      olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
    ext e
    simp [olZLoopVec]
  rw [olBitWeight, hsupp, olZLoop_card]

/-- Source contract for `QecReproduction.olZLoop_kernel` with the stated hypotheses. -/
lemma olZLoop_kernel [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 0 := by
  classical
  by_cases h : Lx ≤ Ly
  · unfold olZLoopVec
    rw [olZLoop, ite_eq_left h]
    exact olXCycle_kernel hLx (0 : Fin Ly) (0 : Fin Lz)
  · unfold olZLoopVec
    rw [olZLoop, ite_eq_right h]
    exact olYCycle_kernel hLy (0 : Fin Lx) (0 : Fin Lz)

/-- x-strip at `x=0`, used in the `Lx ≤ Ly` branch. -/
def olXStrip0 : Finset (OLEdge Lx Ly Lz) :=
  (Finset.univ : Finset (Fin Ly × Fin Lz)).image
    (fun p => olEX (0 : Fin Lx) p.1 p.2)

omit [NeZero Ly] in
/-- Source contract for `QecReproduction.mem_xStrip0` with the stated hypotheses. -/
lemma mem_xStrip0 {e : OLEdge Lx Ly Lz} :
    e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔
      ∃ y : Fin Ly, ∃ z : Fin Lz, e = olEX (0 : Fin Lx) y z := by
  simp [olXStrip0, eq_comm]

/-- Source contract for `QecReproduction.card_xy_xStrip0` with the stated hypotheses. -/
lemma card_xy_xStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLy : 3 ≤ Ly) (y : Fin Ly) (z : Fin Lz) :
    (((olFaceBoundary (olFXY (0 : Fin Lx) y z)).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXY, mem_xStrip0, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · have hy : y ≠ olNextY y := fun h => olNextY_ne hLy y h.symm
    simp [Finset.mem_filter, Finset.mem_singleton, hy]

/-- Source contract for `QecReproduction.card_xy_xStrip0_ne` with the stated hypotheses. -/
lemma card_xy_xStrip0_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) (hx : x ≠ 0) :
    (((olFaceBoundary (olFXY x y z)).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXY, mem_xStrip0, hx, Finset.filter_insert, olEX, olEY]

/-- Source contract for `QecReproduction.card_xz_xStrip0` with the stated hypotheses. -/
lemma card_xz_xStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFXZ (0 : Fin Lx) y i)).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXZ, mem_xStrip0, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY, olEZ]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · simp [Finset.mem_filter, Finset.mem_singleton, olZ_ne_succ]

/-- Source contract for `QecReproduction.card_xz_xStrip0_ne` with the stated hypotheses. -/
lemma card_xz_xStrip0_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (hx : x ≠ 0) :
    (((olFaceBoundary (olFXZ x y i)).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXZ, mem_xStrip0, hx, Finset.filter_insert, olEX, olEZ]

/-- Source contract for `QecReproduction.card_yz_xStrip0` with the stated hypotheses. -/
lemma card_yz_xStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFYZ x y i)).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFYZ, mem_xStrip0, Finset.filter_insert, olEX, olEY, olEZ]

/-- y-strip at `y=0`, used in the `Lx > Ly` branch. -/
def olYStrip0 : Finset (OLEdge Lx Ly Lz) :=
  (Finset.univ : Finset (Fin Lx × Fin Lz)).image
    (fun p => olEY p.1 (0 : Fin Ly) p.2)

omit [NeZero Lx] in
/-- Source contract for `QecReproduction.mem_yStrip0` with the stated hypotheses. -/
lemma mem_yStrip0 {e : OLEdge Lx Ly Lz} :
    e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ↔
      ∃ x : Fin Lx, ∃ z : Fin Lz, e = olEY x (0 : Fin Ly) z := by
  simp [olYStrip0, eq_comm]

/-- Source contract for `QecReproduction.card_xy_yStrip0` with the stated hypotheses. -/
lemma card_xy_yStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (x : Fin Lx) (z : Fin Lz) :
    (((olFaceBoundary (olFXY x (0 : Fin Ly) z)).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFXY, mem_yStrip0, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton]
  · simp [Finset.mem_filter, Finset.mem_singleton, olNextX_ne hLx]

/-- Source contract for `QecReproduction.card_xy_yStrip0_ne` with the stated hypotheses. -/
lemma card_xy_yStrip0_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) (hy : y ≠ 0) :
    (((olFaceBoundary (olFXY x y z)).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXY, mem_yStrip0, hy, Finset.filter_insert, olEX, olEY]

/-- Source contract for `QecReproduction.card_xz_yStrip0` with the stated hypotheses. -/
lemma card_xz_yStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFXZ x y i)).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFXZ, mem_yStrip0, Finset.filter_insert, olEX, olEY, olEZ]

/-- Source contract for `QecReproduction.card_yz_yStrip0` with the stated hypotheses. -/
lemma card_yz_yStrip0 {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (i : Fin (Lz - 1)) :
    (((olFaceBoundary (olFYZ x (0 : Fin Ly) i)).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2) := by
  simp [olFaceBoundary, olFYZ, mem_yStrip0, Finset.filter_insert,
    Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, olEX, olEY, olEZ]
  rw [Finset.card_insert_of_notMem]
  · simp [Finset.filter_singleton, olZ_ne_succ]
  · simp [Finset.mem_filter, Finset.mem_singleton, olZ_ne_succ]

/-- Source contract for `QecReproduction.card_yz_yStrip0_ne` with the stated hypotheses. -/
lemma card_yz_yStrip0_ne {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (hy : y ≠ 0) :
    (((olFaceBoundary (olFYZ x y i)).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0) := by
  simp [olFaceBoundary, olFYZ, mem_yStrip0, hy, Finset.filter_insert, olEX, olEY, olEZ]

/-- Source contract for `QecReproduction.olXStrip0_face_even` with the stated hypotheses. -/
lemma olXStrip0_face_even {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLy : 3 ≤ Ly) (f : OLFace Lx Ly Lz) :
    ((olFaceBoundary f).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0 ∨
    ((olFaceBoundary f).filter
      (fun e => e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2 := by
  classical
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
  · by_cases hx : x = 0
    · subst x; right; exact card_xy_xStrip0 hLy y z
    · left; exact card_xy_xStrip0_ne x y z hx
  · by_cases hx : x = 0
    · subst x; right; exact card_xz_xStrip0 y i
    · left; exact card_xz_xStrip0_ne x y i hx
  · left; exact card_yz_xStrip0 x y i

/-- Source contract for `QecReproduction.olYStrip0_face_even` with the stated hypotheses. -/
lemma olYStrip0_face_even {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (f : OLFace Lx Ly Lz) :
    ((olFaceBoundary f).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 0 ∨
    ((olFaceBoundary f).filter
      (fun e => e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 2 := by
  classical
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
  · by_cases hy : y = 0
    · subst y; right; exact card_xy_yStrip0 hLx x z
    · left; exact card_xy_yStrip0_ne x y z hy
  · left; exact card_xz_yStrip0 x y i
  · by_cases hy : y = 0
    · subst y; right; exact card_yz_yStrip0 x i
    · left; exact card_yz_yStrip0_ne x y i hy

/-- Source contract for `QecReproduction.olHz_mulVec_zero_of_face_even` with the stated hypotheses. -/
lemma olHz_mulVec_zero_of_face_even {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (s : Finset (OLEdge Lx Ly Lz))
    (h : ∀ f : OLFace Lx Ly Lz,
      ((olFaceBoundary f).filter (fun e => e ∈ s)).card = 0 ∨
      ((olFaceBoundary f).filter (fun e => e ∈ s)).card = 2) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (fun e => if e ∈ s then (1 : ZMod 2) else 0) = 0 := by
  classical
  funext f
  change (∑ e, olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e *
    (if e ∈ s then (1 : ZMod 2) else 0)) = 0
  have hprod : ∀ e,
      olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e *
        (if e ∈ s then (1 : ZMod 2) else 0) =
      (if e ∈ olFaceBoundary f ∧ e ∈ s then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : e ∈ olFaceBoundary f <;>
      by_cases h2 : e ∈ s <;> simp [olHz, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if e ∈ olFaceBoundary f ∧ e ∈ s then 1 else 0
  change (∑ e, F e) = 0
  have hsub : (∑ e ∈ olFaceBoundary f, F e) = ∑ e, F e := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx; simp
    · intro x hx hxb; simp [F, hxb]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olFaceBoundary f,
        (if e ∈ olFaceBoundary f ∧ e ∈ s then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olFaceBoundary f,
        @ite (ZMod 2) (e ∈ s) (Classical.propDecidable _) 1 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olFaceBoundary f,
        @ite (ZMod 2) (e ∈ s) (Classical.propDecidable _) 1 0) =
      ((@Finset.filter (OLEdge Lx Ly Lz)
        (fun e => e ∈ s) (fun e => Classical.propDecidable (e ∈ s))
        (olFaceBoundary f)).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2) (fun e => e ∈ s) (olFaceBoundary f)
  rw [hcard]
  rcases h f with h0 | h2
  · rw [h0]; decide
  · rw [h2]; decide

/-- The complementary X-type strip used by the finite Z-loop pairing:
`Lx ≤ Ly` uses all x edges at `x=0`, otherwise all y edges at `y=0`.
This is the structural separator suggested by
`tools/check_open3d_z_separator.py`; its general `ker(Hz)` proof is still open. -/
def olXSeparatorForZ : Finset (OLEdge Lx Ly Lz) :=
  if Lx ≤ Ly then
    (Finset.univ : Finset (Fin Ly × Fin Lz)).image
      (fun p => olEX (0 : Fin Lx) p.1 p.2)
  else
    (Finset.univ : Finset (Fin Lx × Fin Lz)).image
      (fun p => olEY p.1 (0 : Fin Ly) p.2)

def olXSeparatorForZVec : OLEdge Lx Ly Lz -> ZMod 2 :=
  fun e => if e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then 1 else 0

/-- Source contract for `QecReproduction.olXSeparatorForZ_inter_olZLoop_card` with the stated hypotheses. -/
lemma olXSeparatorForZ_inter_olZLoop_card [NeZero Lz] :
    ((olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).filter
      (fun e => e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card = 1 := by
  classical
  by_cases h : Lx ≤ Ly
  · rw [olXSeparatorForZ, ite_eq_left h, olZLoop, ite_eq_left h, olXCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Ly × Fin Lz)).filter
          (fun p => olEX (0 : Fin Lx) p.1 p.2 ∈
            (Finset.univ.image (fun x : Fin Lx => olEX x (0 : Fin Ly) (0 : Fin Lz))))) =
        ({(0 : Fin Ly), (0 : Fin Ly)} : Finset (Fin Ly)) ×ˢ
          ({(0 : Fin Lz)} : Finset (Fin Lz)) := by
      -- The intersection with the x-cycle is only the corner (0,0).
      ext p
      simp [olEX, Finset.mem_product, eq_comm, and_left_comm, and_assoc]
    rw [hfilter]
    simp
  · rw [olXSeparatorForZ, ite_eq_right h, olZLoop, ite_eq_right h, olYCycle, Finset.filter_image]
    have hfilter :
        ((Finset.univ : Finset (Fin Lx × Fin Lz)).filter
          (fun p => olEY p.1 (0 : Fin Ly) p.2 ∈
            (Finset.univ.image (fun y : Fin Ly => olEY (0 : Fin Lx) y (0 : Fin Lz))))) =
        ({(0 : Fin Lx)} : Finset (Fin Lx)) ×ˢ
          ({(0 : Fin Lz)} : Finset (Fin Lz)) := by
      ext p
      simp [olEY, Finset.mem_product, eq_comm, and_left_comm, and_assoc]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1 h2
      · intro hp
        exact ⟨by rw [hp], by rw [hp]⟩
    rw [hfilter]
    simp

/-- Source contract for `QecReproduction.olHz_mulVec_olXSeparatorForZ` with the stated hypotheses. -/
lemma olHz_mulVec_olXSeparatorForZ {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olXSeparatorForZVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 0 := by
  by_cases h : Lx ≤ Ly
  · have hEq : olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) =
        olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
      unfold olXSeparatorForZ
      rw [ite_eq_left h]
      rfl
    unfold olXSeparatorForZVec
    rw [hEq]
    change (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (fun e => if e ∈ olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) = 0
    exact olHz_mulVec_zero_of_face_even (olXStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olXStrip0_face_even hLy)
  · have hEq : olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) =
        olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
      unfold olXSeparatorForZ
      rw [ite_eq_right h]
      rfl
    unfold olXSeparatorForZVec
    rw [hEq]
    change (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (fun e => if e ∈ olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) = 0
    exact olHz_mulVec_zero_of_face_even (olYStrip0 (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olYStrip0_face_even hLx)

/-- Source contract for `QecReproduction.olDot_xSeparatorForZ_zLoop` with the stated hypotheses. -/
lemma olDot_xSeparatorForZ_zLoop [NeZero Lz] :
    dotProduct (olXSeparatorForZVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 1 := by
  classical
  let : DecidablePred (fun e => e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) :=
    fun e => Classical.propDecidable _
  rw [dotProduct]
  have hprod : ∀ e,
      olXSeparatorForZVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e *
        olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e =
      (if e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
        e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) := by
    intro e
    by_cases h1 : e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) <;>
      by_cases h2 : e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) <;>
      simp [olXSeparatorForZVec, olZLoopVec, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  have hsub : (∑ e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        (if e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
          e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0)) =
      ∑ e, (if e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
        e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) := by
    refine Finset.sum_subset ?_ ?_
    · intro e he; simp
    · intro e he hnot
      simp [hnot]
  rw [← hsub]
  have hboundary :
      (∑ e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        (if e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∧
          e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0)) =
      (∑ e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        if e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
        if e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) then (1 : ZMod 2) else 0) =
      (((olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).filter
        (fun e => e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).card : ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => e ∈ olZLoop (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
      (olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))
  rw [hcard, olXSeparatorForZ_inter_olZLoop_card]
  decide

/-- Source contract for `QecReproduction.olZLoop_not_stabilizer` with the stated hypotheses. -/
theorem olZLoop_not_stabilizer [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∉
      LinearMap.range (Matrix.mulVecLin (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) := by
  intro hz
  have hzero := olDot_eq_zero_of_mem_range_transpose
    (M := olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) hz
    (olHz_mulVec_olXSeparatorForZ (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy)
  rw [dotProduct_comm, olDot_xSeparatorForZ_zLoop] at hzero
  norm_num at hzero

/-- In the square case `Lx = Ly`, the new minimal Z loop coincides with the
separator loop; the existing X band then gives odd intersection.  The
non-square case is not asserted. -/
theorem olZLoop_not_stabilizer_of_eq [NeZero Lz] (h : Lx = Ly)
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∉
      LinearMap.range (Matrix.mulVecLin (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) := by
  subst Ly
  intro hz
  have hloop : olZLoopVec (Lx:=Lx) (Ly:=Lx) (Lz:=Lz) =
      olZSeparatorVec (Lx:=Lx) (Ly:=Lx) (Lz:=Lz) := by
    funext e
    simp [olZLoopVec, olZSeparatorVec, olZLoop, olZSeparatorLoop]
  have hzero := olDot_eq_zero_of_mem_range_transpose
    (M := olHz (Lx:=Lx) (Ly:=Lx) (Lz:=Lz)) hz
    (olHz_mul_xBand (Lx:=Lx) (Ly:=Lx) (Lz:=Lz) hLx hLy)
  rw [hloop, dotProduct_comm, olDot_xBand_zSeparator] at hzero
  norm_num at hzero

/-- The Ly=2 specialization of the weak C1 lower bound.  This is only
`weight >= 2`; the hoped-for `weight >= 2*Lz` remains open. -/
theorem ly2_olXLogical_weight_ge_two {Lx Lz : Nat} [NeZero Lx]
    (x : OLEdge Lx 2 Lz -> ZMod 2)
    (hx : (olHz (Lx:=Lx) (Ly:=2) (Lz:=Lz)).mulVec x = 0)
    (hne : x ≠ 0) :
    2 ≤ olBitWeight (Lx:=Lx) (Ly:=2) (Lz:=Lz) x :=
  olXLogical_weight_ge_two (Lx:=Lx) (Ly:=2) (Lz:=Lz) x hx hne

/-- The constructed minimal Z loop has weight at least two (indeed
`min Lx Ly >= 3` for the selected slab). -/
theorem olZLoop_weight_ge_two [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
      (olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) := by
  rw [olZLoop_weight]
  exact Nat.le_min.mpr ⟨hLx, hLy⟩ |>.trans' (by decide : (2:Nat) ≤ 3)

/-- Weak distance lower bounds for the general slab: both X-type and Z-type
nonzero logical vectors have weight at least two.  Exact C1 distances remain
finite MILP evidence and are not asserted here. -/
theorem slab_distance_weak_lower_bounds [NeZero Lz]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (∀ x : OLEdge Lx Ly Lz -> ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0 → x ≠ 0 →
      2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x) ∧
    (∀ v : OLEdge Lx Ly Lz -> ZMod 2,
      (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 → v ≠ 0 →
      2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v) ∧
    2 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
      (olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) := by
  exact ⟨fun x hx hne => olXLogical_weight_ge_two x hx hne,
    fun v hv hne => olZLogical_weight_ge_two v hv hne,
    olZLoop_weight_ge_two hLx hLy⟩


/-- Distinct edges have distinct unordered endpoint sets. -/
lemma olNextX_nextX_ne (hLx : 3 ≤ Lx) (x : Fin Lx) :
    olNextX (olNextX x) ≠ x := by
  intro h
  have hv : (olNextX (olNextX x)).val = x.val := congrArg Fin.val h
  simp [olNextX] at hv
  have hxlt : x.val < Lx := x.isLt
  by_cases h1 : x.val + 1 < Lx
  · by_cases h2 : x.val + 1 + 1 < Lx
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have h2eq : x.val + 1 + 1 = Lx := by omega
      rw [h2eq, Nat.mod_self] at hv
      omega
  · have hlast : x.val = Lx - 1 := by omega
    have hxone : x.val + 1 + 1 = Lx + 1 := by omega
    rw [hxone, Nat.add_mod_left] at hv
    have h1lt : 1 < Lx := by omega
    rw [Nat.mod_eq_of_lt h1lt] at hv
    omega

/-- Source contract for `QecReproduction.olNextY_nextY_ne` with the stated hypotheses. -/
lemma olNextY_nextY_ne (hLy : 3 ≤ Ly) (y : Fin Ly) :
    olNextY (olNextY y) ≠ y := by
  intro h
  have hv : (olNextY (olNextY y)).val = y.val := congrArg Fin.val h
  simp [olNextY] at hv
  have hylt : y.val < Ly := y.isLt
  by_cases h1 : y.val + 1 < Ly
  · by_cases h2 : y.val + 1 + 1 < Ly
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have h2eq : y.val + 1 + 1 = Ly := by omega
      rw [h2eq, Nat.mod_self] at hv
      omega
  · have hlast : y.val = Ly - 1 := by omega
    have hyone : y.val + 1 + 1 = Ly + 1 := by omega
    rw [hyone, Nat.add_mod_left] at hv
    have h1lt : 1 < Ly := by omega
    rw [Nat.mod_eq_of_lt h1lt] at hv
    omega

/-- Source contract for `QecReproduction.mem_of_support_eq` with the stated hypotheses. -/
lemma mem_of_support_eq {e1 e2 : OLEdge Lx Ly Lz} {v : OLVertex Lx Ly Lz}
    (h : olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 =
      olEdgeSupport e2)
    (hv : v ∈ olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1) :
    v ∈ olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e2 :=
  (congrArg (fun s => v ∈ s) h).mp hv

/-- Source contract for `QecReproduction.olEdgeSupport_card_two` with the stated hypotheses. -/
lemma olEdgeSupport_card_two (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (e : OLEdge Lx Ly Lz) :
    (olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e).card = 2 := by
  rcases e with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,i⟩
  · have hne : (x, y, z) ≠ (olNextX x, y, z) := by
      intro h
      have hx : x = olNextX x := congrArg (fun p : OLVertex Lx Ly Lz => p.1) h
      exact olNextX_ne hLx x hx.symm
    simp [olEdgeSupport, hne]
  · have hne : (x, y, z) ≠ (x, olNextY y, z) := by
      intro h
      have hy : y = olNextY y := congrArg (fun p : OLVertex Lx Ly Lz => p.2.1) h
      exact olNextY_ne hLy y hy.symm
    simp [olEdgeSupport, hne]
  · have hne : (x, y, olZ i) ≠ (x, y, olZSucc i) := by
      intro h
      have hi : olZ i = olZSucc i := congrArg (fun p : OLVertex Lx Ly Lz => p.2.2) h
      exact olZ_ne_succ i hi
    simp [olEdgeSupport, hne]

/-- Source contract for `QecReproduction.olEdgeSupport_injective` with the stated hypotheses. -/
lemma olEdgeSupport_injective (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    Function.Injective (olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) := by
  intro e1 e2 h
  rcases e1 with ⟨x1,y1,z1⟩ | ⟨x1,y1,z1⟩ | ⟨x1,y1,i1⟩ <;>
    rcases e2 with ⟨x2,y2,z2⟩ | ⟨x2,y2,z2⟩ | ⟨x2,y2,i2⟩
  · -- x-x
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hhigh1 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hlow1
    have hhigh : (olNextX x1, y1, z1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with hlow | hlow <;> rcases hhigh with hhigh | hhigh
    · rcases hlow with ⟨hx, hy, hz⟩; simp [olEX, hx, hy, hz]
    · rcases hlow with ⟨hx, hy, hz⟩; simp [olEX, hx, hy, hz]
    · rcases hlow with ⟨hx, hy, hz⟩; rcases hhigh with ⟨hnx, _, _⟩
      have hfix : olNextX (olNextX x2) = x2 := by
        calc olNextX (olNextX x2) = olNextX x1 := by rw [hx]
          _ = x2 := hnx
      exact False.elim (olNextX_nextX_ne hLx x2 hfix)
    · rcases hlow with ⟨hx, hy, hz⟩; rcases hhigh with ⟨hnx, _, _⟩
      have hfix : olNextX (olNextX x2) = olNextX x2 := by
        calc olNextX (olNextX x2) = olNextX x1 := by rw [hx]
          _ = olNextX x2 := hnx
      exact False.elim (olNextX_ne hLx (olNextX x2) hfix)
  · -- x-y
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hhigh1 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hlow1
    have hhigh : (olNextX x1, y1, z1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨hx1,_,_⟩ | ⟨hx1,_,_⟩ <;> rcases hhigh with ⟨hx2,_,_⟩ | ⟨hx2,_,_⟩
    all_goals
      have hfix : olNextX x1 = x1 := by rw [hx2]; exact hx1.symm
      exact False.elim (olNextX_ne hLx x1 hfix)
  · -- x-z
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hlow0
    have hhigh0 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEX x1 y1 z1) := by simp [olEdgeSupport, olEX]
    have hhigh1 : (olNextX x1, y1, z1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hlow1
    have hhigh : (olNextX x1, y1, z1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨hx1,_,_⟩ | ⟨hx1,_,_⟩ <;> rcases hhigh with ⟨hx2,_,_⟩ | ⟨hx2,_,_⟩
    all_goals
      have hfix : olNextX x1 = x1 := by rw [hx2]; exact hx1.symm
      exact False.elim (olNextX_ne hLx x1 hfix)
  · -- y-x
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hhigh1 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hlow1
    have hhigh : (x1, olNextY y1, z1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨_, hy1, _⟩ | ⟨_, hy1, _⟩ <;> rcases hhigh with ⟨_, hy2, _⟩ | ⟨_, hy2, _⟩
    all_goals
      have hfix : olNextY y1 = y1 := by rw [hy2]; exact hy1.symm
      exact False.elim (olNextY_ne hLy y1 hfix)
  · -- y-y
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hhigh1 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hlow1
    have hhigh : (x1, olNextY y1, z1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with hlow | hlow <;> rcases hhigh with hhigh | hhigh
    · rcases hlow with ⟨hx, hy, hz⟩; simp [olEY, hx, hy, hz]
    · rcases hlow with ⟨hx, hy, hz⟩; simp [olEY, hx, hy, hz]
    · rcases hlow with ⟨hx, hy, hz⟩; rcases hhigh with ⟨_, hny, _⟩
      have hfix : olNextY (olNextY y2) = y2 := by
        calc olNextY (olNextY y2) = olNextY y1 := by rw [hy]
          _ = y2 := hny
      exact False.elim (olNextY_nextY_ne hLy y2 hfix)
    · rcases hlow with ⟨hx, hy, hz⟩; rcases hhigh with ⟨_, hny, _⟩
      have hfix : olNextY (olNextY y2) = olNextY y2 := by
        calc olNextY (olNextY y2) = olNextY y1 := by rw [hy]
          _ = olNextY y2 := hny
      exact False.elim (olNextY_ne hLy (olNextY y2) hfix)
  · -- y-z
    have hlow0 : (x1, y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hlow1 : (x1, y1, z1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEY x1 y1 z1) := by simp [olEdgeSupport, olEY]
    have hhigh1 : (x1, olNextY y1, z1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, z1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hlow1
    have hhigh : (x1, olNextY y1, z1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨_, hy1, _⟩ | ⟨_, hy1, _⟩ <;> rcases hhigh with ⟨_, hy2, _⟩ | ⟨_, hy2, _⟩
    all_goals
      have hfix : olNextY y1 = y1 := by rw [hy2]; exact hy1.symm
      exact False.elim (olNextY_ne hLy y1 hfix)
  · -- z-x
    have hlow0 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hlow1 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hhigh1 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEX x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, olZ i1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hlow1
    have hhigh : (x1, y1, olZSucc i1) ∈ ({(x2, y2, z2), (olNextX x2, y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEX] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨_,_,hz1⟩ | ⟨_,_,hz1⟩ <;> rcases hhigh with ⟨_,_,hz2⟩ | ⟨_,_,hz2⟩
    all_goals
      have hfix : olZ i1 = olZSucc i1 := by rw [hz1, hz2]
      exact False.elim (olZ_ne_succ i1 hfix)
  · -- z-y
    have hlow0 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hlow1 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hhigh1 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEY x2 y2 z2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, olZ i1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hlow1
    have hhigh : (x1, y1, olZSucc i1) ∈ ({(x2, y2, z2), (x2, olNextY y2, z2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEY] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨_,_,hz1⟩ | ⟨_,_,hz1⟩ <;> rcases hhigh with ⟨_,_,hz2⟩ | ⟨_,_,hz2⟩
    all_goals
      have hfix : olZ i1 = olZSucc i1 := by rw [hz1, hz2]
      exact False.elim (olZ_ne_succ i1 hfix)
  · -- z-z
    have hlow0 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hlow1 : (x1, y1, olZ i1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hlow0
    have hhigh0 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEZ x1 y1 i1) := by simp [olEdgeSupport, olEZ]
    have hhigh1 : (x1, y1, olZSucc i1) ∈ olEdgeSupport (olEZ x2 y2 i2) := mem_of_support_eq h hhigh0
    have hlow : (x1, y1, olZ i1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hlow1
    have hhigh : (x1, y1, olZSucc i1) ∈ ({(x2, y2, olZ i2), (x2, y2, olZSucc i2)} : Finset (OLVertex Lx Ly Lz)) := by simpa [olEdgeSupport, olEZ] using hhigh1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hlow hhigh
    rcases hlow with ⟨hx, hy, hzlow⟩ | ⟨hx, hy, hzlow⟩ <;>
      rcases hhigh with ⟨_, _, hzhigh⟩ | ⟨_, _, hzhigh⟩
    · have hv1 : i1.val = i2.val := by simpa [olZ] using congrArg Fin.val hzlow
      have hv2 : i1.val + 1 = i2.val := by simpa [olZSucc, olZ] using congrArg Fin.val hzhigh
      omega
    · have hv1 : i1.val = i2.val := by simpa [olZ] using congrArg Fin.val hzlow
      have hv2 : i1.val + 1 = i2.val + 1 := by simpa [olZSucc] using congrArg Fin.val hzhigh
      have hii : i1 = i2 := Fin.ext (by omega)
      simp [olEZ, hx, hy, hii]
    · have hv1 : i1.val = i2.val + 1 := by simpa [olZ, olZSucc] using congrArg Fin.val hzlow
      have hv2 : i1.val + 1 = i2.val := by simpa [olZSucc, olZ] using congrArg Fin.val hzhigh
      omega
    · have hv1 : i1.val = i2.val + 1 := by simpa [olZ, olZSucc] using congrArg Fin.val hzlow
      have hv2 : i1.val + 1 = i2.val + 1 := by simpa [olZSucc] using congrArg Fin.val hzhigh
      omega


/-- A weight-two vector cannot lie in the kernel of `olHx`. -/
lemma olZLogical_weight_ne_two (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 2) : False := by
  classical
  let s : Finset (OLEdge Lx Ly Lz) :=
    Finset.univ.filter (fun e => x e ≠ 0)
  have hcard : s.card = 2 := by simpa [olBitWeight, s] using hw
  obtain ⟨e1, e2, h12, hs⟩ := Finset.card_eq_two.mp hcard
  have hmem1 : e1 ∈ s := by rw [hs]; simp
  have hmem2 : e2 ∈ s := by rw [hs]; simp
  have hx1nz : x e1 ≠ 0 := by simpa [s] using hmem1
  have hx2nz : x e2 ≠ 0 := by simpa [s] using hmem2
  have hx1 : x e1 = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e1) with h | h
    · exact False.elim (hx1nz h)
    · exact h
  have hx2 : x e2 = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e2) with h | h
    · exact False.elim (hx2nz h)
    · exact h
  have hother : ∀ e, e ≠ e1 -> e ≠ e2 -> x e = 0 := by
    intro e he1 he2
    by_contra hne
    have hmem : e ∈ s := by
      change e ∈ Finset.univ.filter (fun e => x e ≠ 0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    have hmem' : e ∈ ({e1, e2} : Finset (OLEdge Lx Ly Lz)) := by
      rw [← hs]
      exact hmem
    rcases Finset.mem_insert.mp hmem' with h | h
    · exact he1 h
    · exact he2 (Finset.mem_singleton.mp h)
  have hsupp_ne : olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 ≠
      olEdgeSupport e2 := by
    intro heq
    exact h12 (olEdgeSupport_injective hLx hLy heq)
  let d : Finset (OLVertex Lx Ly Lz) :=
    olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 \
      olEdgeSupport e2
  have hdne : d.Nonempty := by
    by_contra hd
    have hdempty : d = ∅ := Finset.not_nonempty_iff_eq_empty.mp hd
    have hsub : olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 ⊆
        olEdgeSupport e2 := Finset.sdiff_eq_empty_iff_subset.mp hdempty
    have hc1 := olEdgeSupport_card_two (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy e1
    have hc2 := olEdgeSupport_card_two (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy e2
    have heq : olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 =
        olEdgeSupport e2 := by
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hsupp_ne heq
  obtain ⟨v, hv⟩ := hdne
  have hv1 : v ∈ olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 :=
    (Finset.mem_sdiff.mp hv).1
  have hv2 : v ∉ olEdgeSupport (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e2 :=
    (Finset.mem_sdiff.mp hv).2
  have hrow : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x v = 1 := by
    rw [show (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x v =
        ∑ e, (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) v e * x e by
      rfl]
    rw [Finset.sum_eq_single e1]
    · simp [olHx, hv1, hx1]
    · intro e _ he1
      by_cases he2 : e = e2
      · subst he2
        simp [olHx, hv2]
      · have hx0 := hother e he1 he2
        simp [hx0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ e1))
  have hzero := congrFun hx v
  rw [hrow] at hzero
  norm_num at hzero

/-- Source contract for `QecReproduction.olZLogical_weight_ge_three` with the stated hypotheses. -/
theorem olZLogical_weight_ge_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hne : x ≠ 0) :
    3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x ≤ 2 := by omega
  have h2 := olZLogical_weight_ge_two (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x hx hne
  have hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 2 := by omega
  exact olZLogical_weight_ne_two hLx hLy x hx hw


/-! ## Separating faces for the `Hz` kernel

For every edge we choose two incident faces of different orientations.  Their
intersection is exactly that edge; hence two distinct edges can be separated
by a face.  This reduces the weight-two exclusion for `ker(Hz)` to a single
face evaluation, without an edge-pair case split. -/

def olZInterval (hLz : 2 ≤ Lz) (z : Fin Lz) : Fin (Lz - 1) :=
  if h : z.val < Lz - 1 then ⟨z.val, h⟩
  else ⟨Lz - 2, by omega⟩

/-- Source contract for `QecReproduction.olZ_mem_interval` with the stated hypotheses. -/
lemma olZ_mem_interval (hLz : 2 ≤ Lz) (z : Fin Lz) :
    z = olZ (Lz:=Lz) (olZInterval (Lz:=Lz) hLz z) ∨
    z = olZSucc (Lz:=Lz) (olZInterval (Lz:=Lz) hLz z) := by
  by_cases h : z.val < Lz - 1
  · left
    apply Fin.ext
    simp [olZ, olZInterval, h]
  · right
    apply Fin.ext
    have hzle : z.val = Lz - 1 := by have := z.isLt; omega
    have hi : (olZInterval (Lz:=Lz) hLz z).val = Lz - 2 := by
      simp [olZInterval, h]
    simp [olZSucc, hi]
    omega

/-- Source contract for `QecReproduction.olEX_mem_olFXY` with the stated hypotheses. -/
lemma olEX_mem_olFXY (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEX x y z ∈ olFaceBoundary (olFXY x y z) := by
  simp [olFXY, olFaceBoundary, olEX]

/-- Source contract for `QecReproduction.olEX_mem_olFXZ_interval` with the stated hypotheses. -/
lemma olEX_mem_olFXZ_interval (hLz : 2 ≤ Lz)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEX x y z ∈ olFaceBoundary (olFXZ x y (olZInterval (Lz:=Lz) hLz z)) := by
  let i := olZInterval (Lz:=Lz) hLz z
  have hi : z = olZ (Lz:=Lz) i ∨ z = olZSucc (Lz:=Lz) i := by
    simpa [i] using olZ_mem_interval (Lz:=Lz) hLz z
  change olEX x y z ∈ olFaceBoundary (olFXZ x y i)
  rcases hi with h | h
  · rw [h]; simp [olFXZ, olFaceBoundary, olEX]
  · rw [h]; simp [olFXZ, olFaceBoundary, olEX]

/-- Source contract for `QecReproduction.olEY_mem_olFXY_prev` with the stated hypotheses. -/
lemma olEY_mem_olFXY_prev (hLx : 3 ≤ Lx)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEY x y z ∈ olFaceBoundary (olFXY (olPrevX (Lx:=Lx) x) y z) := by
  have h := olNextX_prevX (Lx:=Lx) hLx x
  simp [olFXY, olFaceBoundary, olEY, h]

/-- Source contract for `QecReproduction.olEY_mem_olFYZ_interval` with the stated hypotheses. -/
lemma olEY_mem_olFYZ_interval (hLz : 2 ≤ Lz)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    olEY x y z ∈ olFaceBoundary (olFYZ x y (olZInterval (Lz:=Lz) hLz z)) := by
  let i := olZInterval (Lz:=Lz) hLz z
  have hi : z = olZ (Lz:=Lz) i ∨ z = olZSucc (Lz:=Lz) i := by
    simpa [i] using olZ_mem_interval (Lz:=Lz) hLz z
  change olEY x y z ∈ olFaceBoundary (olFYZ x y i)
  rcases hi with h | h
  · rw [h]; simp [olFYZ, olFaceBoundary, olEY]
  · rw [h]; simp [olFYZ, olFaceBoundary, olEY]

/-- Source contract for `QecReproduction.olEZ_mem_olFXZ_prev` with the stated hypotheses. -/
lemma olEZ_mem_olFXZ_prev (hLx : 3 ≤ Lx)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    olEZ x y i ∈ olFaceBoundary (olFXZ (olPrevX (Lx:=Lx) x) y i) := by
  have h := olNextX_prevX (Lx:=Lx) hLx x
  simp [olFXZ, olFaceBoundary, olEZ, h]

/-- Source contract for `QecReproduction.olEZ_mem_olFYZ_prev` with the stated hypotheses. -/
lemma olEZ_mem_olFYZ_prev (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    olEZ x y i ∈ olFaceBoundary (olFYZ x (olPrevY (Ly:=Ly) y) i) := by
  have h := olNextY_prevY (Ly:=Ly) hLy y
  simp [olFYZ, olFaceBoundary, olEZ, h]

/-- Source contract for `QecReproduction.olFXY_FXZ_inter_X` with the stated hypotheses. -/
lemma olFXY_FXZ_inter_X (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    ∀ e : OLEdge Lx Ly Lz,
      e ∈ olFaceBoundary (olFXY x y z) →
      e ∈ olFaceBoundary (olFXZ x y (olZInterval (Lz:=Lz) hLz z)) →
      e = olEX x y z := by
  classical
  let i := olZInterval (Lz:=Lz) hLz z
  have hzi : z = olZ (Lz:=Lz) i ∨ z = olZSucc (Lz:=Lz) i := by
    simpa [i] using olZ_mem_interval (Lz:=Lz) hLz z
  intro e h1 h2
  rcases e with ⟨x2, y2, z2⟩ | ⟨x2, y2, z2⟩ | ⟨x2, y2, i2⟩
  · simp only [olFXY, olFXZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ, olNextY_ne hLy y]
    rcases h2 with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
    · subst x2; subst y2
      rcases h1 with ⟨_, _, hz⟩ | ⟨_, hy', _⟩
      · exact ⟨rfl, rfl, hz⟩
      · exact False.elim (olNextY_ne hLy y hy'.symm)
    · subst x2; subst y2
      rcases h1 with ⟨_, _, hz⟩ | ⟨_, hy', _⟩
      · exact ⟨rfl, rfl, hz⟩
      · exact False.elim (olNextY_ne hLy y hy'.symm)
  · simp only [olFXY, olFXZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]
  · simp only [olFXY, olFXZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]


/-- Source contract for `QecReproduction.olFXY_FYZ_inter_Y` with the stated hypotheses. -/
lemma olFXY_FYZ_inter_Y (hLx : 3 ≤ Lx) (hLz : 2 ≤ Lz)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    ∀ e : OLEdge Lx Ly Lz,
      e ∈ olFaceBoundary (olFXY (olPrevX (Lx:=Lx) x) y z) →
      e ∈ olFaceBoundary (olFYZ x y (olZInterval (Lz:=Lz) hLz z)) →
      e = olEY x y z := by
  classical
  let i := olZInterval (Lz:=Lz) hLz z
  have hzi : z = olZ (Lz:=Lz) i ∨ z = olZSucc (Lz:=Lz) i := by
    simpa [i] using olZ_mem_interval (Lz:=Lz) hLz z
  intro e h1 h2
  rcases e with ⟨x2, y2, z2⟩ | ⟨x2, y2, z2⟩ | ⟨x2, y2, i2⟩
  · simp only [olFXY, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]
  · simp only [olFXY, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ, olNextX_prevX (Lx:=Lx) hLx x]
    rcases h2 with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
    · subst x2; subst y2
      rcases h1 with ⟨_, _, hz⟩ | ⟨hprev, _, _⟩
      · exact ⟨rfl, rfl, hz⟩
      · exact False.elim (olPrevX_ne (Lx:=Lx) hLx x hprev.symm)
    · subst x2; subst y2
      rcases h1 with ⟨_, _, hz⟩ | ⟨hprev, _, _⟩
      · exact ⟨rfl, rfl, hz⟩
      · exact False.elim (olPrevX_ne (Lx:=Lx) hLx x hprev.symm)
  · simp only [olFXY, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]


/-- Source contract for `QecReproduction.olFXZ_FYZ_inter_Z` with the stated hypotheses. -/
lemma olFXZ_FYZ_inter_Z (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    ∀ e : OLEdge Lx Ly Lz,
      e ∈ olFaceBoundary (olFXZ (olPrevX (Lx:=Lx) x) y i) →
      e ∈ olFaceBoundary (olFYZ x (olPrevY (Ly:=Ly) y) i) →
      e = olEZ x y i := by
  intro e h1 h2
  rcases e with ⟨x2, y2, z2⟩ | ⟨x2, y2, z2⟩ | ⟨x2, y2, i2⟩
  · simp only [olFXZ, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]
  · simp only [olFXZ, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ]
  · simp only [olFXZ, olFYZ, olFaceBoundary, Finset.mem_insert,
      Finset.mem_singleton, olEX, olEY, olEZ, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and] at h1 h2
    simp_all [olEX, olEY, olEZ,
      olNextX_prevX (Lx:=Lx) hLx x,
      olNextY_prevY (Ly:=Ly) hLy y,
      olPrevX_ne (Lx:=Lx) hLx x,
      olPrevY_ne (Ly:=Ly) hLy y]
    have hx2 : x2 = x := by
      rcases h2 with h | h <;> exact h.1
    have hy2 : y2 = y := by
      rcases h1 with h | h <;> exact h.2.1
    have hi2 : i2 = i := by
      rcases h1 with h | h <;> exact h.2.2
    exact ⟨hx2, hy2, hi2⟩


/-- Source contract for `QecReproduction.olEdge_separating_face` with the stated hypotheses. -/
lemma olEdge_separating_face (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∀ e1 e2 : OLEdge Lx Ly Lz, e1 ≠ e2 →
      ∃ f : OLFace Lx Ly Lz,
        e1 ∈ olFaceBoundary f ∧ e2 ∉ olFaceBoundary f := by
  intro e1 e2 hne
  rcases e1 with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · by_cases h2 : e2 ∈ olFaceBoundary
        (olFXZ x y (olZInterval (Lz:=Lz) hLz z))
    · refine ⟨olFXY x y z, olEX_mem_olFXY x y z, ?_⟩
      intro h1
      have heq : e2 = olEX x y z :=
        olFXY_FXZ_inter_X (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLy hLz x y z e2 h1 h2
      exact hne heq.symm
    · exact ⟨olFXZ x y (olZInterval (Lz:=Lz) hLz z),
        olEX_mem_olFXZ_interval hLz x y z, h2⟩
  · by_cases h2 : e2 ∈ olFaceBoundary
        (olFYZ x y (olZInterval (Lz:=Lz) hLz z))
    · refine ⟨olFXY (olPrevX (Lx:=Lx) x) y z,
        olEY_mem_olFXY_prev hLx x y z, ?_⟩
      intro h1
      have heq : e2 = olEY x y z :=
        olFXY_FYZ_inter_Y (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLz x y z e2 h1 h2
      exact hne heq.symm
    · exact ⟨olFYZ x y (olZInterval (Lz:=Lz) hLz z),
        olEY_mem_olFYZ_interval hLz x y z, h2⟩
  · by_cases h2 : e2 ∈ olFaceBoundary
        (olFYZ x (olPrevY (Ly:=Ly) y) i)
    · refine ⟨olFXZ (olPrevX (Lx:=Lx) x) y i,
        olEZ_mem_olFXZ_prev hLx x y i, ?_⟩
      intro h1
      have heq : e2 = olEZ x y i :=
        olFXZ_FYZ_inter_Z (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy x y i e2 h1 h2
      exact hne heq.symm
    · exact ⟨olFYZ x (olPrevY (Ly:=Ly) y) i,
        olEZ_mem_olFYZ_prev hLy x y i, h2⟩


def olSingleEdgeVec (e : OLEdge Lx Ly Lz) : OLEdge Lx Ly Lz -> ZMod 2 :=
  fun e' => if e' = e then 1 else 0

/-- Source contract for `QecReproduction.olHz_mulVec_singleEdgeVec_of_mem` with the stated hypotheses. -/
lemma olHz_mulVec_singleEdgeVec_of_mem {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (e : OLEdge Lx Ly Lz) (f : OLFace Lx Ly Lz)
    (hf : e ∈ olFaceBoundary f) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e) f = 1 := by
  apply olHz_mulVec_single (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
    (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e) e
  · simp [olSingleEdgeVec]
  · intro e' hne
    simp [olSingleEdgeVec, hne]
  · exact hf

/-- Source contract for `QecReproduction.olHz_mulVec_singleEdgeVec_of_not_mem` with the stated hypotheses. -/
lemma olHz_mulVec_singleEdgeVec_of_not_mem {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (e : OLEdge Lx Ly Lz) (f : OLFace Lx Ly Lz)
    (hf : e ∉ olFaceBoundary f) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e) f = 0 := by
  rw [show (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e) f =
      ∑ e', olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) f e' *
        olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e e' by
    simp [Matrix.mulVec, dotProduct, olHz]]
  rw [Finset.sum_eq_single e]
  · simp [olHz, hf]
  · intro e' _ hne
    simp [olSingleEdgeVec, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ e))

/-- A weight-two vector cannot lie in `ker(Hz)`: a separating face sees exactly
one of the two support edges. -/
lemma olXLogical_weight_ne_two (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 2) : False := by
  classical
  let s : Finset (OLEdge Lx Ly Lz) :=
    Finset.univ.filter (fun e => x e ≠ 0)
  have hcard : s.card = 2 := by simpa [olBitWeight, s] using hw
  obtain ⟨e1, e2, h12, hs⟩ := Finset.card_eq_two.mp hcard
  have hmem1 : e1 ∈ s := by rw [hs]; simp
  have hmem2 : e2 ∈ s := by rw [hs]; simp
  have hx1nz : x e1 ≠ 0 := by simpa [s] using hmem1
  have hx2nz : x e2 ≠ 0 := by simpa [s] using hmem2
  have hx1 : x e1 = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e1) with h | h
    · exact False.elim (hx1nz h)
    · exact h
  have hx2 : x e2 = 1 := by
    rcases ol_zmod_eq_zero_or_one (x e2) with h | h
    · exact False.elim (hx2nz h)
    · exact h
  have hother : ∀ e, e ≠ e1 -> e ≠ e2 -> x e = 0 := by
    intro e he1 he2
    by_contra hne
    have hmem : e ∈ s := by
      change e ∈ Finset.univ.filter (fun e => x e ≠ 0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    have hmem' : e ∈ ({e1, e2} : Finset (OLEdge Lx Ly Lz)) := by
      rw [← hs]
      exact hmem
    rcases Finset.mem_insert.mp hmem' with h | h
    · exact he1 h
    · exact he2 (Finset.mem_singleton.mp h)
  have hxeq : x = olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1 +
      olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e2 := by
    funext e
    by_cases he1 : e = e1
    · subst e
      simp [olSingleEdgeVec, hx1, h12, h12.symm]
    · by_cases he2 : e = e2
      · subst e
        simp [olSingleEdgeVec, hx2, h12, h12.symm]
      · have hx0 := hother e he1 he2
        simp [olSingleEdgeVec, he1, he2, hx0]
  obtain ⟨f, hf1, hf2⟩ :=
    olEdge_separating_face (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hLz e1 e2 h12
  have hrow1 : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e1) f = 1 :=
    olHz_mulVec_singleEdgeVec_of_mem e1 f hf1
  have hrow2 : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) e2) f = 0 :=
    olHz_mulVec_singleEdgeVec_of_not_mem e2 f hf2
  have hzero := congrFun hx f
  rw [hxeq, Matrix.mulVec_add] at hzero
  simp [hrow1, hrow2] at hzero



/-- Every nonzero vector in `ker(Hz)` has weight at least three. -/
theorem olXLogical_weight_ge_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (x : OLEdge Lx Ly Lz -> ZMod 2)
    (hx : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0)
    (hne : x ≠ 0) :
    3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x := by
  by_contra hlt
  have h2 := olXLogical_weight_ge_two (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x hx hne
  have hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x = 2 := by omega
  exact olXLogical_weight_ne_two hLx hLy hLz x hx hw

/-- Symmetric weight-three lower bound for the general open-boundary slab:
`Lx,Ly >= 3` and `Lz >= 2`.  This is a codeword-weight lower bound, not an
exact-distance theorem. -/
theorem slab_distance_lower_bound_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (hLz : 2 ≤ Lz) :
    (∀ x : OLEdge Lx Ly Lz -> ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec x = 0 → x ≠ 0 →
      3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) x) ∧
    (∀ v : OLEdge Lx Ly Lz -> ZMod 2,
      (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 → v ≠ 0 →
      3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v) := by
  exact ⟨fun x hx hne => olXLogical_weight_ge_three hLx hLy hLz x hx hne,
    fun v hv hne => olZLogical_weight_ge_three hLx hLy v hv hne⟩



/-! ## Weight-three obstruction for the attempted four-weight bound

The proposed symmetric `dX,dZ >= 4` bound does not hold for the open slab with
odd periodic directions.  The x-cycle at `y=0,z=0` has weight `Lx`; when
`Lx=3` it is a nonzero weight-three vector in `ker(Hx)`.  Thus the second
conjunct of any direct `slab_distance_lower_bound_four` statement is false.
This is an exact obstruction, not a proof of the attempted bound.
-/

/-- On the `3 x 3 x 2` slab, the periodic x-cycle has weight 3 and lies in
`ker(Hx)`.  This is a counterexample to the proposed all-slab `dZ >= 4` bound. -/
theorem slab_weight_three_counterexample :
    (olHx (Lx:=3) (Ly:=3) (Lz:=2)).mulVec
        (olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2)) = 0 ∧
      olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2) ≠ 0 ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=2)
        (olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2)) = 3 ∧
      olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2) ∉
        LinearMap.range (Matrix.mulVecLin
          (olHz (Lx:=3) (Ly:=3) (Lz:=2))ᵀ) := by
  classical
  refine ⟨olZLoop_kernel (Lx:=3) (Ly:=3) (Lz:=2) (by decide) (by decide), ?_, ?_, ?_⟩
  · intro hzero
    have hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2)
        (olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2)) = 3 := by
      simpa using olZLoop_weight (Lx:=3) (Ly:=3) (Lz:=2)
    have h0 : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2)
        (olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2)) = 0 := by
      simp [olBitWeight, hzero]
    omega
  · simpa using olZLoop_weight (Lx:=3) (Ly:=3) (Lz:=2)
  · exact olZLoop_not_stabilizer (Lx:=3) (Ly:=3) (Lz:=2)
      (by decide) (by decide)

/-- The symmetric four-weight lower bound cannot hold as stated for the
general open slab: its `ker(Hx)` half already fails on `3 x 3 x 2`. -/
theorem slab_distance_lower_bound_four_false :
    ¬ (∀ v : OLEdge 3 3 2 → ZMod 2,
        (olHx (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0 → v ≠ 0 →
        4 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v) := by
  intro h
  have hcx := slab_weight_three_counterexample
  have h4 := h (olZLoopVec (Lx:=3) (Ly:=3) (Lz:=2)) hcx.1 hcx.2.1
  rw [hcx.2.2.1] at h4
  omega


/-- Exact Z-distance for the square `3 x 3` slab with `Lz >= 2`: every nonzero
logical Z (a `ker(Hx)` vector outside `rowspace(Hz)`) has weight at least 3,
and the periodic x-cycle supplies a logical Z of weight exactly 3.  Thus the
minimum logical Z weight is 3 for every `Lz >= 2`. -/
theorem dZ_eq_three_of_square_three {Lz : Nat} (hLz : 2 ≤ Lz) :
    (∀ v : OLEdge 3 3 Lz → ZMod 2,
      (olHx (Lx:=3) (Ly:=3) (Lz:=Lz)).mulVec v = 0 →
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHz (Lx:=3) (Ly:=3) (Lz:=Lz))ᵀ) →
      3 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v) ∧
    (∃ v : OLEdge 3 3 Lz → ZMod 2,
      (olHx (Lx:=3) (Ly:=3) (Lz:=Lz)).mulVec v = 0 ∧
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHz (Lx:=3) (Ly:=3) (Lz:=Lz))ᵀ) ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v = 3) := by
  classical
  have : NeZero Lz := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · intro v hvker hvnot
    have hvne : v ≠ 0 := by
      intro h0
      exact hvnot (by
        rw [h0]
        exact ⟨0, by simp⟩)
    exact olZLogical_weight_ge_three (Lx:=3) (Ly:=3)
      (by decide) (by decide) v hvker hvne
  · refine ⟨olZLoopVec (Lx:=3) (Ly:=3) (Lz:=Lz), ?_, ?_, ?_⟩
    · exact olZLoop_kernel (Lx:=3) (Ly:=3) (Lz:=Lz) (by decide) (by decide)
    · exact olZLoop_not_stabilizer (Lx:=3) (Ly:=3) (Lz:=Lz)
        (by decide) (by decide)
    · simpa using olZLoop_weight (Lx:=3) (Ly:=3) (Lz:=Lz)



namespace SlabFaceDegree

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

noncomputable def faceSet (e : OLEdge Lx Ly Lz) : Finset (OLFace Lx Ly Lz) := by
  classical
  exact Finset.univ.filter (fun f => e ∈ olFaceBoundary f)

/-- Source contract for `QecReproduction.SlabFaceDegree.mem_faceSet` with the stated hypotheses. -/
lemma mem_faceSet {e : OLEdge Lx Ly Lz} {f : OLFace Lx Ly Lz} :
    f ∈ faceSet e ↔ e ∈ olFaceBoundary f := by
  simp [faceSet]

private lemma three_le_card_of_three {α : Type*} [DecidableEq α]
    {s : Finset α} {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    simp [hab, hac, hbc]
  simpa [hcard] using Finset.card_le_card hsub

/-- Source contract for `QecReproduction.SlabFaceDegree.faceSet_card_ge_three` with the stated hypotheses. -/
theorem faceSet_card_ge_three (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (e : OLEdge Lx Ly Lz) : 3 ≤ (faceSet e).card := by
  classical
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · -- x edge
    let f1 := olFXY x y z
    let f2 := olFXY x (olPrevY y) z
    let f3 := olFXZ x y (olZInterval (Lz:=Lz) hLz z)
    have h1 : f1 ∈ faceSet (olEX x y z) := by
      rw [mem_faceSet]; exact olEX_mem_olFXY x y z
    have h2 : f2 ∈ faceSet (olEX x y z) := by
      rw [mem_faceSet]
      simp [f2, olFXY, olFaceBoundary, olEX, olNextY_prevY hLy y]
    have h3 : f3 ∈ faceSet (olEX x y z) := by
      rw [mem_faceSet]; exact olEX_mem_olFXZ_interval hLz x y z
    have h12 : f1 ≠ f2 := by
      intro h
      simp [f1, f2, olFXY] at h
      exact olPrevY_ne hLy y h.symm
    have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFXZ]
    have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFXZ]
    exact three_le_card_of_three h1 h2 h3 h12 h13 h23
  · -- y edge
    let f1 := olFXY (olPrevX x) y z
    let f2 := olFXY x y z
    let f3 := olFYZ x y (olZInterval (Lz:=Lz) hLz z)
    have h1 : f1 ∈ faceSet (olEY x y z) := by
      rw [mem_faceSet]; exact olEY_mem_olFXY_prev hLx x y z
    have h2 : f2 ∈ faceSet (olEY x y z) := by
      rw [mem_faceSet]; simp [f2, olFXY, olFaceBoundary, olEY]
    have h3 : f3 ∈ faceSet (olEY x y z) := by
      rw [mem_faceSet]; exact olEY_mem_olFYZ_interval hLz x y z
    have h12 : f1 ≠ f2 := by
      intro h
      simp [f1, f2, olFXY] at h
      exact olPrevX_ne hLx x h
    have h13 : f1 ≠ f3 := by simp [f1, f3, olFXY, olFYZ]
    have h23 : f2 ≠ f3 := by simp [f2, f3, olFXY, olFYZ]
    exact three_le_card_of_three h1 h2 h3 h12 h13 h23
  · -- z edge
    let f1 := olFXZ x y i
    let f2 := olFXZ (olPrevX x) y i
    let f3 := olFYZ x y i
    have h1 : f1 ∈ faceSet (olEZ x y i) := by
      rw [mem_faceSet]; simp [f1, olFXZ, olFaceBoundary, olEZ]
    have h2 : f2 ∈ faceSet (olEZ x y i) := by
      rw [mem_faceSet]; exact olEZ_mem_olFXZ_prev hLx x y i
    have h3 : f3 ∈ faceSet (olEZ x y i) := by
      rw [mem_faceSet]; simp [f3, olFYZ, olFaceBoundary, olEZ]
    have h12 : f1 ≠ f2 := by
      intro h
      simp [f1, f2, olFXZ] at h
      exact olPrevX_ne hLx x h.symm
    have h13 : f1 ≠ f3 := by simp [f1, f3, olFXZ, olFYZ]
    have h23 : f2 ≠ f3 := by simp [f2, f3, olFXZ, olFYZ]
    exact three_le_card_of_three h1 h2 h3 h12 h13 h23

end SlabFaceDegree

end QecReproduction
