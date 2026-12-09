module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# General Lx x Ly x 2 open-boundary slab incidence

Data are edges of a cubical complex with periodic x/y and open z (two layers).
X checks are vertices; Z checks are faces.  The z=0 boundary keeps xy, xz and
yz faces; the z=1 boundary keeps only xy faces.  This file defines the general family for `Lx,Ly >= 3` and proves compatibility
`ogHx * ogHzᵀ = 0`; rank/k generalisations remain residual.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Matrix

namespace QecReproduction

/-- The non-degenerate general family requires both periodic directions to have
length at least three; length two gives duplicate wrap edges/self-loops in the
simple-graph model and is recorded separately as a finite degenerate case. -/
def OGSize (Lx Ly : Nat) : Prop := 3 ≤ Lx ∧ 3 ≤ Ly

abbrev OGVertex (Lx Ly : Nat) := Fin Lx × Fin Ly × Fin 2
abbrev OGEdgeBase (Lx Ly : Nat) := Fin Lx × Fin Ly × Fin 2
abbrev OGEdgeZ (Lx Ly : Nat) := Fin Lx × Fin Ly
abbrev OGEdge (Lx Ly : Nat) :=
  OGEdgeBase Lx Ly ⊕ (OGEdgeBase Lx Ly ⊕ OGEdgeZ Lx Ly)
abbrev OGFace (Lx Ly : Nat) :=
  (Fin Lx × Fin Ly) ⊕ ((Fin Lx × Fin Ly) ⊕
    ((Fin Lx × Fin Ly) ⊕ (Fin Lx × Fin Ly)))

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

def ogZ0 : Fin 2 := ⟨0, by decide⟩
def ogZ1 : Fin 2 := ⟨1, by decide⟩

/-- Source contract for `QecReproduction.ogZ0_ne_ogZ1` with the stated hypotheses. -/
lemma ogZ0_ne_ogZ1 : ogZ0 ≠ ogZ1 := by decide
/-- Source contract for `QecReproduction.ogZ1_ne_ogZ0` with the stated hypotheses. -/
lemma ogZ1_ne_ogZ0 : ogZ1 ≠ ogZ0 := by decide

def ogNextX (x : Fin Lx) : Fin Lx :=
  ⟨(x.val + 1) % Lx, Nat.mod_lt _ (Nat.pos_of_neZero Lx)⟩
def ogNextY (y : Fin Ly) : Fin Ly :=
  ⟨(y.val + 1) % Ly, Nat.mod_lt _ (Nat.pos_of_neZero Ly)⟩

def ogEX (x : Fin Lx) (y : Fin Ly) (z : Fin 2) : OGEdge Lx Ly :=
  Sum.inl (x, y, z)
def ogEY (x : Fin Lx) (y : Fin Ly) (z : Fin 2) : OGEdge Lx Ly :=
  Sum.inr (Sum.inl (x, y, z))
def ogEZ (x : Fin Lx) (y : Fin Ly) : OGEdge Lx Ly :=
  Sum.inr (Sum.inr (x, y))

def ogFXY0 (x : Fin Lx) (y : Fin Ly) : OGFace Lx Ly := Sum.inl (x, y)
def ogFXY1 (x : Fin Lx) (y : Fin Ly) : OGFace Lx Ly :=
  Sum.inr (Sum.inl (x, y))
def ogFXZ (x : Fin Lx) (y : Fin Ly) : OGFace Lx Ly :=
  Sum.inr (Sum.inr (Sum.inl (x, y)))
def ogFYZ (x : Fin Lx) (y : Fin Ly) : OGFace Lx Ly :=
  Sum.inr (Sum.inr (Sum.inr (x, y)))

def ogEdgeSupport : OGEdge Lx Ly -> Finset (OGVertex Lx Ly)
  | Sum.inl (x, y, z) => {(x, y, z), (ogNextX x, y, z)}
  | Sum.inr (Sum.inl (x, y, z)) => {(x, y, z), (x, ogNextY y, z)}
  | Sum.inr (Sum.inr (x, y)) => {(x, y, ogZ0), (x, y, ogZ1)}

def ogFaceBoundary : OGFace Lx Ly -> Finset (OGEdge Lx Ly)
  | Sum.inl (x, y) =>
      {ogEX x y ogZ0, ogEY (ogNextX x) y ogZ0,
       ogEX x (ogNextY y) ogZ0, ogEY x y ogZ0}
  | Sum.inr (Sum.inl (x, y)) =>
      {ogEX x y ogZ1, ogEY (ogNextX x) y ogZ1,
       ogEX x (ogNextY y) ogZ1, ogEY x y ogZ1}
  | Sum.inr (Sum.inr (Sum.inl (x, y))) =>
      {ogEX x y ogZ0, ogEZ (ogNextX x) y,
       ogEX x y ogZ1, ogEZ x y}
  | Sum.inr (Sum.inr (Sum.inr (x, y))) =>
      {ogEY x y ogZ0, ogEZ x (ogNextY y),
       ogEY x y ogZ1, ogEZ x y}

def ogHx : Matrix (OGVertex Lx Ly) (OGEdge Lx Ly) (ZMod 2) :=
  fun v e => if v ∈ ogEdgeSupport e then 1 else 0

def ogHz : Matrix (OGFace Lx Ly) (OGEdge Lx Ly) (ZMod 2) :=
  fun f e => if e ∈ ogFaceBoundary f then 1 else 0

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.ogCardVertex` with the stated hypotheses. -/
lemma ogCardVertex :
    Fintype.card (OGVertex Lx Ly) = 2 * Lx * Ly := by
  simp [OGVertex, Fintype.card_prod, Fintype.card_fin]
  ring

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.ogCardEdge` with the stated hypotheses. -/
lemma ogCardEdge :
    Fintype.card (OGEdge Lx Ly) = 5 * Lx * Ly := by
  simp [OGEdge, OGEdgeBase, OGEdgeZ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  ring

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.ogCardFace` with the stated hypotheses. -/
lemma ogCardFace :
    Fintype.card (OGFace Lx Ly) = 4 * Lx * Ly := by
  simp [OGFace, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- Source contract for `QecReproduction.ogNextX_ne` with the stated hypotheses. -/
lemma ogNextX_ne (hLx : 3 ≤ Lx) (x : Fin Lx) : ogNextX x ≠ x := by
  intro h
  have hv : (x.val + 1) % Lx = x.val := by
    simpa [ogNextX] using congrArg Fin.val h
  by_cases hlt : x.val + 1 < Lx
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hxeq : x.val = Lx - 1 := by omega
    have hz : (x.val + 1) % Lx = 0 := by
      rw [show x.val + 1 = Lx by omega, Nat.mod_self]
    rw [hz] at hv
    omega

/-- Source contract for `QecReproduction.ogNextY_ne` with the stated hypotheses. -/
lemma ogNextY_ne (hLy : 3 ≤ Ly) (y : Fin Ly) : ogNextY y ≠ y := by
  intro h
  have hv : (y.val + 1) % Ly = y.val := by
    simpa [ogNextY] using congrArg Fin.val h
  by_cases hlt : y.val + 1 < Ly
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hyeq : y.val = Ly - 1 := by omega
    have hz : (y.val + 1) % Ly = 0 := by
      rw [show y.val + 1 = Ly by omega, Nat.mod_self]
    rw [hz] at hv
    omega


set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.ogFXY0_vertex_incidence` with the stated hypotheses. -/
lemma ogFXY0_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (v : OGVertex Lx Ly) :
    ((ogFaceBoundary (ogFXY0 x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 0 ∨
    ((ogFaceBoundary (ogFXY0 x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 2 := by
  have hnx : x ≠ ogNextX x := fun h => ogNextX_ne hLx x h.symm
  have hny : y ≠ ogNextY y := fun h => ogNextY_ne hLy y h.symm
  have hnx' : ogNextX x ≠ x := ogNextX_ne hLx x
  have hny' : ogNextY y ≠ y := ogNextY_ne hLy y
  by_cases hv0 : v = (x, y, ogZ0)
  · subst hv0; right
    simp [ogFaceBoundary, ogFXY0, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv1 : v = (ogNextX x, y, ogZ0)
  · subst hv1; right
    simp [ogFaceBoundary, ogFXY0, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv2 : v = (ogNextX x, ogNextY y, ogZ0)
  · subst hv2; right
    simp [ogFaceBoundary, ogFXY0, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv3 : v = (x, ogNextY y, ogZ0)
  · subst hv3; right
    simp [ogFaceBoundary, ogFXY0, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  · left
    simp [ogFaceBoundary, ogFXY0, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hv0, hv1, hv2, hv3]



set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.ogFXZ_vertex_incidence` with the stated hypotheses. -/
lemma ogFXZ_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (v : OGVertex Lx Ly) :
    ((ogFaceBoundary (ogFXZ x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 0 ∨
    ((ogFaceBoundary (ogFXZ x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 2 := by
  have hnx : x ≠ ogNextX x := fun h => ogNextX_ne hLx x h.symm
  have hny : y ≠ ogNextY y := fun h => ogNextY_ne hLy y h.symm
  have hnx' : ogNextX x ≠ x := ogNextX_ne hLx x
  have hny' : ogNextY y ≠ y := ogNextY_ne hLy y
  by_cases hv0 : v = (x, y, ogZ0)
  · subst hv0; right
    simp [ogFaceBoundary, ogFXZ, ogEX, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv1 : v = (ogNextX x, y, ogZ0)
  · subst hv1; right
    simp [ogFaceBoundary, ogFXZ, ogEX, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv2 : v = (ogNextX x, y, ogZ1)
  · subst hv2; right
    simp [ogFaceBoundary, ogFXZ, ogEX, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv3 : v = (x, y, ogZ1)
  · subst hv3; right
    simp [ogFaceBoundary, ogFXZ, ogEX, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  · left
    simp [ogFaceBoundary, ogFXZ, ogEX, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hv0, hv1, hv2, hv3]



set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.ogFYZ_vertex_incidence` with the stated hypotheses. -/
lemma ogFYZ_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (v : OGVertex Lx Ly) :
    ((ogFaceBoundary (ogFYZ x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 0 ∨
    ((ogFaceBoundary (ogFYZ x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 2 := by
  have hnx : x ≠ ogNextX x := fun h => ogNextX_ne hLx x h.symm
  have hny : y ≠ ogNextY y := fun h => ogNextY_ne hLy y h.symm
  have hnx' : ogNextX x ≠ x := ogNextX_ne hLx x
  have hny' : ogNextY y ≠ y := ogNextY_ne hLy y
  by_cases hv0 : v = (x, y, ogZ0)
  · subst hv0; right
    simp [ogFaceBoundary, ogFYZ, ogEY, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv1 : v = (x, ogNextY y, ogZ0)
  · subst hv1; right
    simp [ogFaceBoundary, ogFYZ, ogEY, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv2 : v = (x, ogNextY y, ogZ1)
  · subst hv2; right
    simp [ogFaceBoundary, ogFYZ, ogEY, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv3 : v = (x, y, ogZ1)
  · subst hv3; right
    simp [ogFaceBoundary, ogFYZ, ogEY, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  · left
    simp [ogFaceBoundary, ogFYZ, ogEY, ogEZ, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hv0, hv1, hv2, hv3]



set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.ogFXY1_vertex_incidence` with the stated hypotheses. -/
lemma ogFXY1_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (v : OGVertex Lx Ly) :
    ((ogFaceBoundary (ogFXY1 x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 0 ∨
    ((ogFaceBoundary (ogFXY1 x y)).filter (fun e => v ∈ ogEdgeSupport e)).card = 2 := by
  have hnx : x ≠ ogNextX x := fun h => ogNextX_ne hLx x h.symm
  have hny : y ≠ ogNextY y := fun h => ogNextY_ne hLy y h.symm
  have hnx' : ogNextX x ≠ x := ogNextX_ne hLx x
  have hny' : ogNextY y ≠ y := ogNextY_ne hLy y
  by_cases hv0 : v = (x, y, ogZ1)
  · subst hv0; right
    simp [ogFaceBoundary, ogFXY1, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv1 : v = (ogNextX x, y, ogZ1)
  · subst hv1; right
    simp [ogFaceBoundary, ogFXY1, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv2 : v = (ogNextX x, ogNextY y, ogZ1)
  · subst hv2; right
    simp [ogFaceBoundary, ogFXY1, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  by_cases hv3 : v = (x, ogNextY y, ogZ1)
  · subst hv3; right
    simp [ogFaceBoundary, ogFXY1, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hnx, hny, hnx', hny']
  · left
    simp [ogFaceBoundary, ogFXY1, ogEX, ogEY, ogEdgeSupport,
      Finset.filter_insert, Finset.filter_singleton, ogZ0_ne_ogZ1, ogZ1_ne_ogZ0, hv0, hv1, hv2, hv3]


/-- Source contract for `QecReproduction.ogFace_vertex_incidence` with the stated hypotheses. -/
lemma ogFace_vertex_incidence (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (f : OGFace Lx Ly) (v : OGVertex Lx Ly) :
    ((ogFaceBoundary f).filter (fun e => v ∈ ogEdgeSupport e)).card = 0 ∨
    ((ogFaceBoundary f).filter (fun e => v ∈ ogEdgeSupport e)).card = 2 := by
  rcases f with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · simpa [ogFXY0] using ogFXY0_vertex_incidence hLx hLy x y v
  · simpa [ogFXY1] using ogFXY1_vertex_incidence hLx hLy x y v
  · simpa [ogFXZ] using ogFXZ_vertex_incidence hLx hLy x y v
  · simpa [ogFYZ] using ogFYZ_vertex_incidence hLx hLy x y v

set_option linter.unusedSimpArgs false in
/-- Source contract for `QecReproduction.ogHx_mul_ogHz_entry` with the stated hypotheses. -/
lemma ogHx_mul_ogHz_entry (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly)
    (v : OGVertex Lx Ly) (f : OGFace Lx Ly) :
    (ogHx (Lx:=Lx) (Ly:=Ly) * (ogHz (Lx:=Lx) (Ly:=Ly))ᵀ) v f = 0 := by
  have hc := ogFace_vertex_incidence hLx hLy f v
  have hprod : ∀ e,
      (if v ∈ ogEdgeSupport e then (1 : ZMod 2) else 0) *
      (if e ∈ ogFaceBoundary f then 1 else 0) =
      (if v ∈ ogEdgeSupport e ∧ e ∈ ogFaceBoundary f then 1 else 0) := by
    intro e
    by_cases h1 : v ∈ ogEdgeSupport e <;>
      by_cases h2 : e ∈ ogFaceBoundary f <;> simp [h1, h2]
  rw [Matrix.mul_apply]
  simp only [ogHx, ogHz, Matrix.transpose_apply]
  rw [Finset.sum_congr rfl (fun e _ => hprod e)]
  rw [Finset.sum_boole]
  have hset :
      (Finset.univ.filter fun e => v ∈ ogEdgeSupport e ∧ e ∈ ogFaceBoundary f) =
        (ogFaceBoundary f).filter (fun e => v ∈ ogEdgeSupport e) := by
    ext e
    simp [and_comm]
  rw [hset]
  rcases hc with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Source contract for `QecReproduction.ogHx_hz_compat` with the stated hypotheses. -/
theorem ogHx_hz_compat (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    ogHx (Lx:=Lx) (Ly:=Ly) * (ogHz (Lx:=Lx) (Ly:=Ly))ᵀ = 0 := by
  ext v f
  exact ogHx_mul_ogHz_entry hLx hLy v f

end QecReproduction
