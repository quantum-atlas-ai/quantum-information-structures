module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# General `Lx x Ly x Lz` open-boundary slab incidence

x and y are periodic; z is open.  This file generalises the fixed `Lz=2`
slab in `Css3DOpenGeneral.lean` to `Lz >= 2`:

* every layer `z : Fin Lz` carries the horizontal `xy` faces;
* every interval `i : Fin (Lz-1)` below the top layer carries both the `xz`
  and `yz` faces.

Equivalently, all layers except the top keep the vertical faces.  The family
matches the `Lz=2` convention (z=0 keeps xy/xz/yz; z=1 keeps only xy).  This
file proves the general counts, compatibility `Hx * Hzᵀ = 0`, and
`rank(Hx) = Lx*Ly*Lz - 1`; general rank(Hz)/k, distance and decoder
statements remain outside this file.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Matrix

namespace QecReproduction

/-- The general slab has two non-degenerate periodic directions and at least
two z layers. -/
def OLSize (Lx Ly Lz : Nat) : Prop := 3 ≤ Lx ∧ 3 ≤ Ly ∧ 2 ≤ Lz

abbrev OLVertex (Lx Ly Lz : Nat) := Fin Lx × Fin Ly × Fin Lz
abbrev OLEdgeBase (Lx Ly Lz : Nat) := Fin Lx × Fin Ly × Fin Lz
abbrev OLEdgeZ (Lx Ly Lz : Nat) := Fin Lx × Fin Ly × Fin (Lz - 1)
abbrev OLEdge (Lx Ly Lz : Nat) :=
  OLEdgeBase Lx Ly Lz ⊕ (OLEdgeBase Lx Ly Lz ⊕ OLEdgeZ Lx Ly Lz)

/-- `XY` faces are indexed by their layer; `XZ` and `YZ` faces are indexed by
the interval between two consecutive layers. -/
abbrev OLFace (Lx Ly Lz : Nat) :=
  (Fin Lx × Fin Ly × Fin Lz) ⊕
    ((Fin Lx × Fin Ly × Fin (Lz - 1)) ⊕
      (Fin Lx × Fin Ly × Fin (Lz - 1)))

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

def olNextX (x : Fin Lx) : Fin Lx :=
  ⟨(x.val + 1) % Lx, Nat.mod_lt _ (Nat.pos_of_neZero Lx)⟩
def olNextY (y : Fin Ly) : Fin Ly :=
  ⟨(y.val + 1) % Ly, Nat.mod_lt _ (Nat.pos_of_neZero Ly)⟩

/-- The lower endpoint of an open z interval, as a vertex layer. -/
def olZ (i : Fin (Lz - 1)) : Fin Lz :=
  ⟨i.val, by omega⟩
/-- The upper endpoint of an open z interval, as a vertex layer. -/
def olZSucc (i : Fin (Lz - 1)) : Fin Lz :=
  ⟨i.val + 1, by omega⟩

/-- Source contract for `QecReproduction.olZ_ne_succ` with the stated hypotheses. -/
lemma olZ_ne_succ (i : Fin (Lz - 1)) : olZ (Lz:=Lz) i ≠ olZSucc (Lz:=Lz) i := by
  intro h
  have hv := congrArg Fin.val h
  simp [olZ, olZSucc] at hv

/-- Source contract for `QecReproduction.olZSucc_ne` with the stated hypotheses. -/
lemma olZSucc_ne (i : Fin (Lz - 1)) : olZSucc (Lz:=Lz) i ≠ olZ (Lz:=Lz) i :=
  fun h => olZ_ne_succ i h.symm

def olEX (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) : OLEdge Lx Ly Lz :=
  Sum.inl (x, y, z)
def olEY (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) : OLEdge Lx Ly Lz :=
  Sum.inr (Sum.inl (x, y, z))
def olEZ (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) : OLEdge Lx Ly Lz :=
  Sum.inr (Sum.inr (x, y, i))

def olFXY (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) : OLFace Lx Ly Lz :=
  Sum.inl (x, y, z)
def olFXZ (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) : OLFace Lx Ly Lz :=
  Sum.inr (Sum.inl (x, y, i))
def olFYZ (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) : OLFace Lx Ly Lz :=
  Sum.inr (Sum.inr (x, y, i))

def olEdgeSupport : OLEdge Lx Ly Lz -> Finset (OLVertex Lx Ly Lz)
  | Sum.inl (x, y, z) => {(x, y, z), (olNextX x, y, z)}
  | Sum.inr (Sum.inl (x, y, z)) => {(x, y, z), (x, olNextY y, z)}
  | Sum.inr (Sum.inr (x, y, i)) => {(x, y, olZ i), (x, y, olZSucc i)}

def olFaceBoundary : OLFace Lx Ly Lz -> Finset (OLEdge Lx Ly Lz)
  | Sum.inl (x, y, z) =>
      {olEX x y z, olEY (olNextX x) y z,
       olEX x (olNextY y) z, olEY x y z}
  | Sum.inr (Sum.inl (x, y, i)) =>
      {olEX x y (olZ i), olEZ (olNextX x) y i,
       olEX x y (olZSucc i), olEZ x y i}
  | Sum.inr (Sum.inr (x, y, i)) =>
      {olEY x y (olZ i), olEZ x (olNextY y) i,
       olEY x y (olZSucc i), olEZ x y i}

def olHx : Matrix (OLVertex Lx Ly Lz) (OLEdge Lx Ly Lz) (ZMod 2) :=
  fun v e => if v ∈ olEdgeSupport e then 1 else 0

def olHz : Matrix (OLFace Lx Ly Lz) (OLEdge Lx Ly Lz) (ZMod 2) :=
  fun f e => if e ∈ olFaceBoundary f then 1 else 0

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olCardVertex` with the stated hypotheses. -/
lemma olCardVertex :
    Fintype.card (OLVertex Lx Ly Lz) = Lx * Ly * Lz := by
  simp [OLVertex, Fintype.card_prod, Fintype.card_fin]
  ring

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olCardEdgeRaw` with the stated hypotheses. -/
lemma olCardEdgeRaw :
    Fintype.card (OLEdge Lx Ly Lz) =
      2 * Lx * Ly * Lz + Lx * Ly * (Lz - 1) := by
  simp [OLEdge, OLEdgeBase, OLEdgeZ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  ring

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olCardFaceRaw` with the stated hypotheses. -/
lemma olCardFaceRaw :
    Fintype.card (OLFace Lx Ly Lz) =
      Lx * Ly * Lz + 2 * (Lx * Ly * (Lz - 1)) := by
  simp [OLFace, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olCardEdge` with the stated hypotheses. -/
lemma olCardEdge (hLz : 2 ≤ Lz) :
    Fintype.card (OLEdge Lx Ly Lz) = Lx * Ly * (3 * Lz - 1) := by
  rw [olCardEdgeRaw]
  have hz : 2 * Lz + (Lz - 1) = 3 * Lz - 1 := by omega
  calc
    2 * Lx * Ly * Lz + Lx * Ly * (Lz - 1)
        = Lx * Ly * (2 * Lz) + Lx * Ly * (Lz - 1) := by ring
    _ = Lx * Ly * (2 * Lz + (Lz - 1)) := by ring
    _ = Lx * Ly * (3 * Lz - 1) := by rw [hz]

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.olCardFace` with the stated hypotheses. -/
lemma olCardFace (hLz : 2 ≤ Lz) :
    Fintype.card (OLFace Lx Ly Lz) = Lx * Ly * (3 * Lz - 2) := by
  rw [olCardFaceRaw]
  have hz : Lz + 2 * (Lz - 1) = 3 * Lz - 2 := by omega
  calc
    Lx * Ly * Lz + 2 * (Lx * Ly * (Lz - 1))
        = Lx * Ly * Lz + Lx * Ly * (2 * (Lz - 1)) := by ring
    _ = Lx * Ly * (Lz + 2 * (Lz - 1)) := by ring
    _ = Lx * Ly * (3 * Lz - 2) := by rw [hz]

/-- Source contract for `QecReproduction.olNextX_ne` with the stated hypotheses. -/
lemma olNextX_ne (hLx : 3 ≤ Lx) (x : Fin Lx) : olNextX x ≠ x := by
  intro h
  have hv : (x.val + 1) % Lx = x.val := by
    simpa [olNextX] using congrArg Fin.val h
  by_cases hlt : x.val + 1 < Lx
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hxeq : x.val = Lx - 1 := by omega
    have hz : (x.val + 1) % Lx = 0 := by
      rw [show x.val + 1 = Lx by omega, Nat.mod_self]
    rw [hz] at hv
    omega

/-- Source contract for `QecReproduction.olNextY_ne` with the stated hypotheses. -/
lemma olNextY_ne (hLy : 3 ≤ Ly) (y : Fin Ly) : olNextY y ≠ y := by
  intro h
  have hv : (y.val + 1) % Ly = y.val := by
    simpa [olNextY] using congrArg Fin.val h
  by_cases hlt : y.val + 1 < Ly
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hyeq : y.val = Ly - 1 := by omega
    have hz : (y.val + 1) % Ly = 0 := by
      rw [show y.val + 1 = Ly by omega, Nat.mod_self]
    rw [hz] at hv
    omega

set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.olFXY_vertex_incidence` with the stated hypotheses. -/
lemma olFXY_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) (v : OLVertex Lx Ly Lz) :
    ((olFaceBoundary (olFXY x y z)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olFaceBoundary (olFXY x y z)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  have hnx : x ≠ olNextX x := fun h => olNextX_ne hLx x h.symm
  have hny : y ≠ olNextY y := fun h => olNextY_ne hLy y h.symm
  have hnx' : olNextX x ≠ x := olNextX_ne hLx x
  have hny' : olNextY y ≠ y := olNextY_ne hLy y
  by_cases hv0 : v = (x, y, z)
  · subst hv0; right
    simp [olFaceBoundary, olFXY, olEX, olEY, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny']
  by_cases hv1 : v = (olNextX x, y, z)
  · subst hv1; right
    simp [olFaceBoundary, olFXY, olEX, olEY, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny']
  by_cases hv2 : v = (olNextX x, olNextY y, z)
  · subst hv2; right
    simp [olFaceBoundary, olFXY, olEX, olEY, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny']
  by_cases hv3 : v = (x, olNextY y, z)
  · subst hv3; right
    simp [olFaceBoundary, olFXY, olEX, olEY, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny']
  · left
    simp [olFaceBoundary, olFXY, olEX, olEY, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hv0, hv1, hv2, hv3]

set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.olFXZ_vertex_incidence` with the stated hypotheses. -/
lemma olFXZ_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (v : OLVertex Lx Ly Lz) :
    ((olFaceBoundary (olFXZ x y i)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olFaceBoundary (olFXZ x y i)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  have hnx : x ≠ olNextX x := fun h => olNextX_ne hLx x h.symm
  have hny : y ≠ olNextY y := fun h => olNextY_ne hLy y h.symm
  have hnx' : olNextX x ≠ x := olNextX_ne hLx x
  have hny' : olNextY y ≠ y := olNextY_ne hLy y
  have hzi : olZ (Lz:=Lz) i ≠ olZSucc (Lz:=Lz) i := olZ_ne_succ i
  have hzi' : olZSucc (Lz:=Lz) i ≠ olZ (Lz:=Lz) i := olZSucc_ne i
  by_cases hv0 : v = (x, y, olZ i)
  · subst hv0; right
    simp [olFaceBoundary, olFXZ, olEX, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv1 : v = (olNextX x, y, olZ i)
  · subst hv1; right
    simp [olFaceBoundary, olFXZ, olEX, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv2 : v = (olNextX x, y, olZSucc i)
  · subst hv2; right
    simp [olFaceBoundary, olFXZ, olEX, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv3 : v = (x, y, olZSucc i)
  · subst hv3; right
    simp [olFaceBoundary, olFXZ, olEX, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  · left
    simp [olFaceBoundary, olFXZ, olEX, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hv0, hv1, hv2, hv3]

set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.olFYZ_vertex_incidence` with the stated hypotheses. -/
lemma olFYZ_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) (v : OLVertex Lx Ly Lz) :
    ((olFaceBoundary (olFYZ x y i)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olFaceBoundary (olFYZ x y i)).filter
      (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  have hnx : x ≠ olNextX x := fun h => olNextX_ne hLx x h.symm
  have hny : y ≠ olNextY y := fun h => olNextY_ne hLy y h.symm
  have hnx' : olNextX x ≠ x := olNextX_ne hLx x
  have hny' : olNextY y ≠ y := olNextY_ne hLy y
  have hzi : olZ (Lz:=Lz) i ≠ olZSucc (Lz:=Lz) i := olZ_ne_succ i
  have hzi' : olZSucc (Lz:=Lz) i ≠ olZ (Lz:=Lz) i := olZSucc_ne i
  by_cases hv0 : v = (x, y, olZ i)
  · subst hv0; right
    simp [olFaceBoundary, olFYZ, olEY, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv1 : v = (x, olNextY y, olZ i)
  · subst hv1; right
    simp [olFaceBoundary, olFYZ, olEY, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv2 : v = (x, olNextY y, olZSucc i)
  · subst hv2; right
    simp [olFaceBoundary, olFYZ, olEY, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  by_cases hv3 : v = (x, y, olZSucc i)
  · subst hv3; right
    simp [olFaceBoundary, olFYZ, olEY, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hnx, hny, hnx', hny', hzi, hzi']
  · left
    simp [olFaceBoundary, olFYZ, olEY, olEZ, olEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, hv0, hv1, hv2, hv3]

/-- Source contract for `QecReproduction.olFace_vertex_incidence` with the stated hypotheses. -/
lemma olFace_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (f : OLFace Lx Ly Lz) (v : OLVertex Lx Ly Lz) :
    ((olFaceBoundary f).filter (fun e => v ∈ olEdgeSupport e)).card = 0 ∨
    ((olFaceBoundary f).filter (fun e => v ∈ olEdgeSupport e)).card = 2 := by
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
  · simpa [olFXY] using olFXY_vertex_incidence hLx hLy x y z v
  · simpa [olFXZ] using olFXZ_vertex_incidence hLx hLy x y i v
  · simpa [olFYZ] using olFYZ_vertex_incidence hLx hLy x y i v

set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.olHx_mul_olHz_entry` with the stated hypotheses. -/
lemma olHx_mul_olHz_entry (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OLVertex Lx Ly Lz) (f : OLFace Lx Ly Lz) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) *
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) v f = 0 := by
  classical
  have hc := olFace_vertex_incidence hLx hLy f v
  have hprod : ∀ e,
      (if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) *
      (if e ∈ olFaceBoundary f then 1 else 0) =
      (if v ∈ olEdgeSupport e ∧ e ∈ olFaceBoundary f then 1 else 0) := by
    intro e
    by_cases h1 : v ∈ olEdgeSupport e <;>
      by_cases h2 : e ∈ olFaceBoundary f <;> simp [h1, h2]
  rw [Matrix.mul_apply]
  simp only [olHx, olHz, Matrix.transpose_apply]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  let F : OLEdge Lx Ly Lz -> ZMod 2 :=
    fun e => if v ∈ olEdgeSupport e ∧ e ∈ olFaceBoundary f then 1 else 0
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
        (if v ∈ olEdgeSupport e ∧ e ∈ olFaceBoundary f then
          (1 : ZMod 2) else 0)) =
      (∑ e ∈ olFaceBoundary f,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  rw [hboundary]
  have hcard :
      (∑ e ∈ olFaceBoundary f,
        if v ∈ olEdgeSupport e then (1 : ZMod 2) else 0) =
      (((olFaceBoundary f).filter (fun e => v ∈ olEdgeSupport e)).card :
        ZMod 2) :=
    Finset.sum_boole (R := ZMod 2)
      (fun e => v ∈ olEdgeSupport e) (olFaceBoundary f)
  rw [hcard]
  rcases hc with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Source contract for `QecReproduction.olHx_hz_compat` with the stated hypotheses. -/
theorem olHx_hz_compat (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) *
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ = 0 := by
  ext v f
  exact olHx_mul_olHz_entry hLx hLy v f


/-- Source contract for `QecReproduction.olSum_ite_pair` with the stated hypotheses. -/
lemma olSum_ite_pair {α : Type} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (f : α → ZMod 2) :
    (∑ x, if x = a ∨ x = b then f x else 0) = f a + f b := by
  rw [Finset.sum_eq_add_of_mem a b (by simp) (by simp) hab]
  · simp
  · intro c hc hcab
    simp [hcab.1, hcab.2]

/-- Source contract for `QecReproduction.olEq_of_add_eq_zero` with the stated hypotheses. -/
lemma olEq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have hb : a = -b := eq_neg_of_add_eq_zero_left h
  simpa using hb

/-- Source contract for `QecReproduction.olKernelX_step` with the stated hypotheses. -/
lemma olKernelX_step (hLx : 3 ≤ Lx) (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    f (x,y,z) = f (olNextX x, y, z) := by
  have h := congrFun hf (olEX x y z)
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEX] at h
  have hne : (x, y, z) ≠ (olNextX x, y, z) := by
    intro hxy
    have hx : x = olNextX x := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.1) hxy
    exact (fun h' => olNextX_ne hLx x h'.symm) hx
  rw [olSum_ite_pair (x,y,z) (olNextX x,y,z) hne f] at h
  exact olEq_of_add_eq_zero h

/-- Source contract for `QecReproduction.olKernelY_step` with the stated hypotheses. -/
lemma olKernelY_step (hLy : 3 ≤ Ly) (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    f (x,y,z) = f (x, olNextY y, z) := by
  have h := congrFun hf (olEY x y z)
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEY] at h
  have hne : (x, y, z) ≠ (x, olNextY y, z) := by
    intro hxy
    have hy : y = olNextY y := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.1) hxy
    exact (fun h' => olNextY_ne hLy y h'.symm) hy
  rw [olSum_ite_pair (x,y,z) (x,olNextY y,z) hne f] at h
  exact olEq_of_add_eq_zero h

/-- Source contract for `QecReproduction.olKernelZ_step` with the stated hypotheses. -/
lemma olKernelZ_step (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    f (x,y,olZ i) = f (x,y,olZSucc i) := by
  have h := congrFun hf (olEZ x y i)
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEZ] at h
  have hne : (x, y, olZ i) ≠ (x, y, olZSucc i) := by
    intro hxy
    have hz : olZ i = olZSucc i := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.2) hxy
    exact olZ_ne_succ i hz
  rw [olSum_ite_pair (x,y,olZ i) (x,y,olZSucc i) hne f] at h
  exact olEq_of_add_eq_zero h
/-- Source contract for `QecReproduction.olKernelX_const` with the stated hypotheses. -/
lemma olKernelX_const (hLx : 3 ≤ Lx) (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    f (x,y,z) = f (0,y,z) := by
  refine Fin.strong_induction_on
    (motive := fun x : Fin Lx => f (x,y,z) = f (0,y,z)) ?_ x
  intro x ih
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < x.val := by
      have hv : x.val ≠ 0 := by
        intro hv
        apply hx
        exact Fin.ext (by simpa using hv)
      omega
    let p : Fin Lx := ⟨x.val - 1, by omega⟩
    have hp_lt : p < x := by
      rw [Fin.lt_def]
      simpa [p] using hxpos
    have hpnext : olNextX p = x := by
      ext
      simp [olNextX, p, Nat.sub_add_cancel hxpos, Nat.mod_eq_of_lt x.isLt]
    have hstep := olKernelX_step hLx f hf p y z
    rw [hpnext] at hstep
    exact hstep.symm.trans (ih p hp_lt)

/-- Source contract for `QecReproduction.olKernelY_const` with the stated hypotheses. -/
lemma olKernelY_const (hLy : 3 ≤ Ly) (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (y : Fin Ly) (z : Fin Lz) :
    f (0,y,z) = f (0,0,z) := by
  refine Fin.strong_induction_on
    (motive := fun y : Fin Ly => f (0,y,z) = f (0,0,z)) ?_ y
  intro y ih
  by_cases hy : y = 0
  · simp [hy]
  · have hypos : 0 < y.val := by
      have hv : y.val ≠ 0 := by
        intro hv
        apply hy
        exact Fin.ext (by simpa using hv)
      omega
    let p : Fin Ly := ⟨y.val - 1, by omega⟩
    have hp_lt : p < y := by
      rw [Fin.lt_def]
      simpa [p] using hypos
    have hpnext : olNextY p = y := by
      ext
      simp [olNextY, p, Nat.sub_add_cancel hypos, Nat.mod_eq_of_lt y.isLt]
    have hstep := olKernelY_step hLy f hf 0 p z
    rw [hpnext] at hstep
    exact hstep.symm.trans (ih p hp_lt)

/-- Source contract for `QecReproduction.olKernelZ_const` with the stated hypotheses. -/
lemma olKernelZ_const [NeZero Lz] (hLz : 2 ≤ Lz) (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (z : Fin Lz) : f (0,0,z) = f (0,0,0) := by
  refine Fin.strong_induction_on
    (motive := fun z : Fin Lz => f (0,0,z) = f (0,0,0)) ?_ z
  intro z ih
  by_cases hz : z = 0
  · simp [hz]
  · have hzpos : 0 < z.val := by
      have hv : z.val ≠ 0 := by
        intro hv
        apply hz
        exact Fin.ext (by simpa using hv)
      omega
    let i : Fin (Lz - 1) := ⟨z.val - 1, by omega⟩
    let p : Fin Lz := ⟨z.val - 1, by omega⟩
    have hp_lt : p < z := by
      rw [Fin.lt_def]
      simpa [p] using hzpos
    have hZi : olZ (Lz:=Lz) i = p := by
      ext
      simp [olZ, i, p]
    have hZsi : olZSucc (Lz:=Lz) i = z := by
      ext
      simp [olZSucc, i]
      rw [Nat.sub_add_cancel hzpos]
    have hstep := olKernelZ_step f hf 0 0 i
    rw [hZi, hZsi] at hstep
    exact hstep.symm.trans (ih p hp_lt)

/-- Source contract for `QecReproduction.olKernel_const` with the stated hypotheses. -/
lemma olKernel_const [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (f : OLVertex Lx Ly Lz -> ZMod 2)
    (hf : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin f = 0)
    (v : OLVertex Lx Ly Lz) : f v = f (0,0,0) := by
  rcases v with ⟨x,y,z⟩
  calc
    f (x,y,z) = f (0,y,z) := olKernelX_const hLx f hf x y z
    _ = f (0,0,z) := olKernelY_const hLy f hf y z
    _ = f (0,0,0) := olKernelZ_const hLz f hf z
/-- Source contract for `QecReproduction.olZMod2_add_self` with the stated hypotheses. -/
lemma olZMod2_add_self (c : ZMod 2) : c + c = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination c * h2

/-- Source contract for `QecReproduction.olConstKernel` with the stated hypotheses. -/
lemma olConstKernel (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (c : ZMod 2) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ.mulVecLin (fun _ => c) = 0 := by
  funext e
  rcases e with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,i⟩
  · simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport]
    rw [olSum_ite_pair (x,y,z) (olNextX x,y,z) (by
      intro h
      have hx : x = olNextX x := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.1) h
      exact (fun h' => olNextX_ne hLx x h'.symm) hx) (fun _ => c)]
    exact olZMod2_add_self c
  · simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport]
    rw [olSum_ite_pair (x,y,z) (x,olNextY y,z) (by
      intro h
      have hy : y = olNextY y := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.1) h
      exact (fun h' => olNextY_ne hLy y h'.symm) hy) (fun _ => c)]
    exact olZMod2_add_self c
  · simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport]
    rw [olSum_ite_pair (x,y,olZ i) (x,y,olZSucc i) (by
      intro h
      have hz : olZ i = olZSucc i := by simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.2) h
      exact olZ_ne_succ i hz) (fun _ => c)]
    exact olZMod2_add_self c

/-- Source contract for `QecReproduction.olHx_rank` with the stated hypotheses. -/
theorem olHx_rank (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).rank = Lx * Ly * Lz - 1 := by
  have : NeZero Lz := ⟨by omega⟩
  let A : Matrix (OLEdge Lx Ly Lz) (OLVertex Lx Ly Lz) (ZMod 2) :=
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ
  have hker : LinearMap.ker A.mulVecLin =
      Submodule.span (ZMod 2)
        ({fun _ : OLVertex Lx Ly Lz => (1 : ZMod 2)} : Set (OLVertex Lx Ly Lz -> ZMod 2)) := by
    ext f
    constructor
    · intro hf
      rw [LinearMap.mem_ker] at hf
      rw [Submodule.mem_span_singleton]
      refine ⟨f (0,0,0), ?_⟩
      funext v
      have hv := olKernel_const hLx hLy hLz f (by simpa [A] using hf) v
      simp [hv]
    · intro hf
      rw [Submodule.mem_span_singleton] at hf
      rcases hf with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      rw [← hc]
      have hc0 : A.mulVecLin (fun _ : OLVertex Lx Ly Lz => (1 : ZMod 2)) = 0 := by
        simpa [A] using olConstKernel hLx hLy 1
      rw [map_smul, hc0, smul_zero]
  have hkerfin : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 1 := by
    rw [hker]
    apply finrank_span_singleton
    intro hzero
    have h0 := congrFun hzero (0,0,0)
    exact one_ne_zero h0
  have hranksum := LinearMap.finrank_range_add_finrank_ker (A.mulVecLin)
  rw [hkerfin, Module.finrank_fintype_fun_eq_card] at hranksum
  rw [olCardVertex] at hranksum
  have hArank : A.rank = Lx * Ly * Lz - 1 := by
    change Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = Lx * Ly * Lz - 1
    omega
  have htrans : (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).rank = A.rank := by
    change (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).rank =
      ((olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ).rank
    exact (Matrix.rank_transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).symm
  rw [htrans, hArank]

end QecReproduction
