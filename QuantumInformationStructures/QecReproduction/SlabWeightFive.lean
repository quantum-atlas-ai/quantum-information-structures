module

/-
# Weight-five investigation on the `3 × 3 × 2` slab

The intended target was a kernel-weight statement: every nonzero vector in
`ker(olHz)` should have weight different from 5, which together with
`slab_3_3_2_dX_ge_five` would give a kernel-weight-six lower bound.

That statement is **false** on `3 × 3 × 2`.  The explicit vector `w5vec` below
is the boundary (vertex star) of the vertex `(0,1,0)`: it has weight 5 and lies
in `ker(olHz)`, and it also lies in the row space of `olHx`.  It is therefore a
stabilizer, not a logical X operator, so it does not contradict the logical
distance `dX = 6` found by the finite MILP scan.

This file records:

* `no_five_zOnly_kernel`: a finite check that no five z-edges alone have zero
  `Hz` syndrome (the `b = 5` z-only subcase);
* `weight_five_kernel_counterexample`: the explicit weight-five kernel vector
  and its weight;
* `w5vec_mem_hx_rowspace`: the same vector is in the `Hx` row space, explaining
  why it is not a logical operator;
* `no_weight_five_b_three`: the `b = 3` case (three z-edges and two horizontal
  edges) is impossible in `ker(Hz)`;
* `weight_five_zSupport_cases`: for weight five, the z-edge count is 1, 3, or 5;
* `weight_five_kernel_mem_range`: every weight-five kernel vector is in the
  `Hx` row space;
* `slab_3_3_2_dX_ge_six`: logical `dX >= 6`;
* `slab_3_3_2_has_weight_six_logical`: an explicit weight-six logical witness.

Together the lower bound and witness give `dX = 6` for this fixed `3 x 3 x 2`
model.  This is not a general slab-family distance theorem, decoder, or
circuit-level claim.  See `WEIGHT5-STUCK.md` for details.
-/

public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction
public import QuantumInformationStructures.QecReproduction.Slab332WeightThree
public import QuantumInformationStructures.QecReproduction.SlabWeightFourStructural

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace SlabWeightFive

open Matrix
open Slab332WeightThree

/-- The unique z-edge over a base position, for `Lz = 2`. -/
def zEdge (p : Fin 3 × Fin 3) : OLEdge 3 3 2 :=
  olEZ p.1 p.2 (0 : Fin (2 - 1))

/-- Indicator vector of a set of base positions, supported only on z-edges. -/
def zOnlyVec (s : Finset (Fin 3 × Fin 3)) : OLEdge 3 3 2 → ZMod 2 :=
  fun e => if e ∈ s.image zEdge then 1 else 0

/-- The x/y boundary size of a set of base positions, counting the four
oriented face directions separately.  It is a small finite helper for the
`b = 1/3` counting discussion in `WEIGHT5-STUCK.md`. -/
def next3 (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, by omega⟩

def zBoundary (s : Finset (Fin 3 × Fin 3)) : Nat :=
  ((Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      (p ∈ s) ≠ ((next3 p.1, p.2) ∈ s))).card +
   (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      (p ∈ s) ≠ ((p.1, next3 p.2) ∈ s))).card)

lemma zBoundary_three_ge_four :
    ∀ s : Finset (Fin 3 × Fin 3), s.card = 3 → 4 ≤ zBoundary s := by
  decide

lemma zBoundary_one :
    ∀ s : Finset (Fin 3 × Fin 3), s.card = 1 → zBoundary s = 4 := by
  decide

/-- The `b = 5` z-only subcase: five z-edges cannot have zero `Hz` syndrome. -/
lemma no_five_zOnly_kernel :
    ∀ s : Finset (Fin 3 × Fin 3), s.card = 5 →
      (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec (zOnlyVec s) ≠ 0 := by
  decide

/-- The five edges incident to the vertex `(0,1,0)`. -/
def w5support : Finset (OLEdge 3 3 2) :=
  {olEY (0 : Fin 3) (0 : Fin 3) (0 : Fin 2),
   olEX (0 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEY (0 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEX (2 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEZ (0 : Fin 3) (1 : Fin 3) (0 : Fin (2 - 1))}

/-- The weight-five vertex-star vector. -/
def w5vec : OLEdge 3 3 2 → ZMod 2 :=
  fun e => if e ∈ w5support then 1 else 0

lemma w5support_card : w5support.card = 5 := by
  decide

lemma w5vec_kernel :
    (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec w5vec = 0 := by
  decide

lemma w5vec_weight :
    olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) w5vec = 5 := by
  decide

/-- Explicit counterexample to the attempted assertion that no nonzero kernel
vector has weight five. -/
theorem weight_five_kernel_counterexample :
    (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec w5vec = 0 ∧
      w5vec ≠ 0 ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) w5vec = 5 := by
  refine ⟨w5vec_kernel, ?_, w5vec_weight⟩
  intro h0
  have hw := w5vec_weight
  rw [h0] at hw
  simp [olBitWeight] at hw

def w5vertex : OLVertex 3 3 2 :=
  ((0 : Fin 3), (1 : Fin 3), (0 : Fin 2))

def w5coeff : OLVertex 3 3 2 → ZMod 2 :=
  fun v => if v = w5vertex then 1 else 0

/-- The counterexample is a stabilizer: it lies in the row space of `Hx`. -/
lemma w5vec_mem_hx_rowspace :
    w5vec ∈ LinearMap.range (Matrix.mulVecLin
      (olHx (Lx:=3) (Ly:=3) (Lz:=2))ᵀ) := by
  refine ⟨w5coeff, ?_⟩
  decide

/-- Every vertex-star vector is a row-space stabilizer.  This supplies the
range certificates for all 18 possible stars once support classification is
available. -/
def vertexStarVec (x y : Fin 3) (z : Fin 2) : OLEdge 3 3 2 → ZMod 2 :=
  fun e => (olHx (Lx:=3) (Ly:=3) (Lz:=2)) (x, y, z) e

def vertexCoeff (x y : Fin 3) (z : Fin 2) : OLVertex 3 3 2 → ZMod 2 :=
  fun v => if v = (x, y, z) then 1 else 0

lemma vertexStar_mem_hx_rowspace (x y : Fin 3) (z : Fin 2) :
    vertexStarVec x y z ∈ LinearMap.range (Matrix.mulVecLin
      (olHx (Lx:=3) (Ly:=3) (Lz:=2))ᵀ) := by
  refine ⟨vertexCoeff x y z, ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

end SlabWeightFive
end QecReproduction

namespace QecReproduction
namespace SlabWeightFive

/-- Whether an edge is a z-edge. -/
def isZ : OLEdge 3 3 2 → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true

/-- The z-edge positions in the support of a vector. -/
def zSupport (v : OLEdge 3 3 2 → ZMod 2) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => v (zEdge p) ≠ 0)

/-- The horizontal edges in the support of a vector. -/
def horizontalSupport (v : OLEdge 3 3 2 → ZMod 2) : Finset (OLEdge 3 3 2) :=
  Finset.univ.filter (fun e => v e ≠ 0 ∧ isZ e = false)

/-- The full support of a vector. -/
def support (v : OLEdge 3 3 2 → ZMod 2) : Finset (OLEdge 3 3 2) :=
  Finset.univ.filter (fun e => v e ≠ 0)

lemma support_card_eq_weight (v : OLEdge 3 3 2 → ZMod 2)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5) :
    (support v).card = 5 := by
  simpa [support, olBitWeight] using hw

lemma zEdge_injective : Function.Injective zEdge := by
  intro p q h
  have h' : p.1 = q.1 ∧ p.2 = q.2 := by simpa [zEdge, olEZ] using h
  exact Prod.ext h'.1 h'.2

/-- The support is the disjoint union of the z-edges and the horizontal
edges. -/
lemma support_eq_union (v : OLEdge 3 3 2 → ZMod 2) :
    support v = (zSupport v).image zEdge ∪ horizontalSupport v := by
  classical
  ext e
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · constructor
    · intro hv
      have hv0 : v (Sum.inl (x, y, z)) ≠ 0 :=
        by simpa [support] using hv
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv0, by rfl⟩))
    · intro h
      rcases Finset.mem_union.mp h with hz | hh
      · rcases Finset.mem_image.mp hz with ⟨p, hp, hpe⟩
        cases hpe
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.1⟩
  · constructor
    · intro hv
      have hv0 : v (Sum.inr (Sum.inl (x, y, z))) ≠ 0 :=
        by simpa [support] using hv
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv0, by rfl⟩))
    · intro h
      rcases Finset.mem_union.mp h with hz | hh
      · rcases Finset.mem_image.mp hz with ⟨p, hp, hpe⟩
        cases hpe
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.1⟩
  · fin_cases i
    constructor
    · intro hv
      have hv0 : v (Sum.inr (Sum.inr (x, y, 0))) ≠ 0 :=
        by simpa [support] using hv
      refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [zEdge, olEZ] using hv0⟩
    · intro h
      rcases Finset.mem_union.mp h with hz | hh
      · rcases Finset.mem_image.mp hz with ⟨p, hp, hpe⟩
        have hpv : v (zEdge p) ≠ 0 := (Finset.mem_filter.mp hp).2
        have hpe' : zEdge p = zEdge (x, y) := by
          simpa [zEdge, olEZ] using hpe
        have hpp : p = (x, y) := zEdge_injective hpe'
        rw [hpp] at hpv
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [zEdge, olEZ] using hpv⟩
      · have hfalse := (Finset.mem_filter.mp hh).2.2
        simp [isZ] at hfalse

lemma image_zSupport_disjoint_horizontal (v : OLEdge 3 3 2 → ZMod 2) :
    Disjoint ((zSupport v).image zEdge) (horizontalSupport v) := by
  rw [Finset.disjoint_left]
  intro e hez heh
  rcases Finset.mem_image.mp hez with ⟨p, hp, rfl⟩
  have hz : isZ (zEdge p) = true := by simp [zEdge, olEZ, isZ]
  have hfalse := (Finset.mem_filter.mp heh).2.2
  rw [hfalse] at hz
  simp at hz

/-- A weight-five support with three z-edges has exactly two horizontal
edges. -/
lemma b3_horizontalSupport_card (v : OLEdge 3 3 2 → ZMod 2)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5)
    (hb : (zSupport v).card = 3) :
    (horizontalSupport v).card = 2 := by
  have hsupp : (support v).card = 5 := support_card_eq_weight v hw
  have hunion := congrArg Finset.card (support_eq_union v)
  rw [Finset.card_union_of_disjoint (image_zSupport_disjoint_horizontal v),
    Finset.card_image_of_injective _ zEdge_injective, hb] at hunion
  rw [hsupp] at hunion
  omega

/-- A face is vertical when it is an `xz` or `yz` face. -/
def isVertical : OLFace 3 3 2 → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- The number of z-edges of a z-support incident to a face. -/
def zCountFace (zs : Finset (Fin 3 × Fin 3)) (f : OLFace 3 3 2) : Nat :=
  (zs.filter (fun p => zEdge p ∈ olFaceBoundary f)).card

/-- The vertical faces incident to exactly one z-edge of the support. -/
def qFacesOf (zs : Finset (Fin 3 × Fin 3)) : Finset (OLFace 3 3 2) :=
  Finset.univ.filter (fun f => isVertical f = true ∧ zCountFace zs f = 1)

def qFaceCount (zs : Finset (Fin 3 × Fin 3)) : Nat :=
  (qFacesOf zs).card

/-- Finite count: three z-edges have at least six incident vertical faces
that contain exactly one of them.  This is the `q >= 6` part of the b=3
counting bridge.  (The naive `q >= 8` bound fails for three consecutive points
on the periodic 3-cycle: the adjacent-pair count can be 3, not just 2.) -/
lemma b3_qFaceCount_ge_six :
    ∀ zs : Finset (Fin 3 × Fin 3), zs.card = 3 → 6 ≤ qFaceCount zs := by
  decide

lemma support_filter_boundary_eq (v : OLEdge 3 3 2 → ZMod 2)
    (f : OLFace 3 3 2) :
    (support v).filter (fun e => e ∈ olFaceBoundary f) =
      (olFaceBoundary f).filter (fun e => v e ≠ 0) := by
  ext e
  simp [support, and_assoc, and_comm, and_left_comm]

/-- If a face contains exactly one z-edge of the support, parity forces it to
contain at least one horizontal support edge. -/
lemma exists_horizontal_of_zCountFace_one
    (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (f : OLFace 3 3 2)
    (hc : zCountFace (zSupport v) f = 1) :
    ∃ e, e ∈ horizontalSupport v ∧ e ∈ olFaceBoundary f := by
  by_contra h
  have hno : ∀ e, e ∈ horizontalSupport v → e ∉ olFaceBoundary f := by
    intro e he hb
    exact h ⟨e, he, hb⟩
  have hempty : (horizontalSupport v).filter
      (fun e => e ∈ olFaceBoundary f) = ∅ := by
    exact Finset.filter_eq_empty_iff.mpr (by
      intro e he
      exact hno e he)
  have hfilter : (support v).filter (fun e => e ∈ olFaceBoundary f) =
      ((zSupport v).image zEdge).filter (fun e => e ∈ olFaceBoundary f) := by
    rw [support_eq_union, Finset.filter_union, hempty, Finset.union_empty]
  have hcard : ((support v).filter (fun e => e ∈ olFaceBoundary f)).card = 1 := by
    rw [hfilter, Finset.filter_image,
      Finset.card_image_of_injective _ zEdge_injective]
    simpa [zCountFace] using hc
  have heven : Even ((support v).filter (fun e => e ∈ olFaceBoundary f)).card := by
    rw [support_filter_boundary_eq]
    exact QecReproduction.Slab332WeightThree.face_even_of_hz_zero332 v hker f
  rw [hcard] at heven
  norm_num at heven

/-- A horizontal edge lies in at most one vertical face. -/
lemma horizontal_vertical_face_unique :
    ∀ e : OLEdge 3 3 2, isZ e = false →
      ((Finset.univ.filter (fun f : OLFace 3 3 2 =>
        isVertical f = true ∧ e ∈ olFaceBoundary f)).card = 1) := by
  decide

/-- The `q` faces inject into the horizontal support: each has a horizontal
edge, and a horizontal edge belongs to only one vertical face. -/
lemma qFaces_card_le_horizontalSupport
    (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0) :
    (qFacesOf (zSupport v)).card ≤ (horizontalSupport v).card := by
  classical
  let q := qFacesOf (zSupport v)
  have hex : ∀ f : {f // f ∈ q},
      ∃ e, e ∈ horizontalSupport v ∧ e ∈ olFaceBoundary f.1 := by
    intro f
    exact exists_horizontal_of_zCountFace_one v hker f.1
      (Finset.mem_filter.mp f.2).2.2
  let e : {f // f ∈ q} → OLEdge 3 3 2 :=
    fun f => Classical.choose (hex f)
  have he_mem : ∀ f : {f // f ∈ q},
      e f ∈ horizontalSupport v ∧ e f ∈ olFaceBoundary f.1 :=
    fun f => Classical.choose_spec (hex f)
  have he_inj : Function.Injective e := by
    intro f g hfg
    have hfmem : f.1 ∈ (Finset.univ.filter (fun a : OLFace 3 3 2 =>
        isVertical a = true ∧ e f ∈ olFaceBoundary a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Finset.mem_filter.mp f.2).2.1
      · exact (he_mem f).2
    have hgmem : g.1 ∈ (Finset.univ.filter (fun a : OLFace 3 3 2 =>
        isVertical a = true ∧ e f ∈ olFaceBoundary a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Finset.mem_filter.mp g.2).2.1
      · simpa [hfg] using (he_mem g).2
    have hz : isZ (e f) = false :=
      (Finset.mem_filter.mp (he_mem f).1).2.2
    have huniq := horizontal_vertical_face_unique (e f) hz
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp huniq
    have hfa : f.1 = a := by
      have := hfmem
      rw [ha] at this
      simpa using this
    have hga : g.1 = a := by
      have := hgmem
      rw [ha] at this
      simpa using this
    exact Subtype.ext (hfa.trans hga.symm)
  let E : Finset (OLEdge 3 3 2) := q.attach.image e
  have hEcard : E.card = q.card := by
    simp [E, Finset.card_image_of_injective _ he_inj]
  have hEsub : E ⊆ horizontalSupport v := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    exact (he_mem f).1
  have hle := Finset.card_le_card hEsub
  rw [hEcard] at hle
  simpa [q] using hle

/-- The b=3 z-support boundary count is at least four.  This packages the
existing finite boundary count for the new `zSupport` predicate. -/
lemma b3_zBoundary_ge_four (v : OLEdge 3 3 2 → ZMod 2)
    (hb : (zSupport v).card = 3) :
    4 ≤ zBoundary (zSupport v) := by
  exact zBoundary_three_ge_four (zSupport v) hb

/-- No weight-five kernel support has exactly three z-edges.  This completes
the `b = 3` subcase of the weight-five classification. -/
theorem no_weight_five_b_three (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (_hne : v ≠ 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5)
    (hcard : (zSupport v).card = 3) : False := by
  have hq : 6 ≤ (qFacesOf (zSupport v)).card :=
    b3_qFaceCount_ge_six (zSupport v) hcard
  have hle : (qFacesOf (zSupport v)).card ≤ (horizontalSupport v).card :=
    qFaces_card_le_horizontalSupport v hker
  have hh : (horizontalSupport v).card = 2 :=
    b3_horizontalSupport_card v hw hcard
  omega


/-- Four vertical faces incident to the unique z-edge over `(x,y)`. -/
def b1Faces (x y : Fin 3) : Finset (OLFace 3 3 2) :=
  {olFXZ x y (0 : Fin (2 - 1)),
   olFXZ (olPrevX x) y (0 : Fin (2 - 1)),
   olFYZ x y (0 : Fin (2 - 1)),
   olFYZ x (olPrevY y) (0 : Fin (2 - 1))}

/-- The eight horizontal edges on the four vertical faces of a unique
z-edge. -/
abbrev B1Index := Fin 2 × Fin 2 × Fin 2

def b1CandidateEdge (x y : Fin 3) (a : B1Index) : OLEdge 3 3 2 :=
  if a.1 = 0 then
    if a.2.1 = 0 then olEX x y a.2.2 else olEX (olPrevX x) y a.2.2
  else
    if a.2.1 = 0 then olEY x y a.2.2 else olEY x (olPrevY y) a.2.2

def b1Candidates (x y : Fin 3) : Finset (OLEdge 3 3 2) :=
  {olEX x y 0, olEX x y 1, olEX (olPrevX x) y 0, olEX (olPrevX x) y 1,
   olEY x y 0, olEY x y 1, olEY x (olPrevY y) 0, olEY x (olPrevY y) 1}

lemma b1Candidates_eq_image (x y : Fin 3) :
    b1Candidates x y = Finset.univ.image (b1CandidateEdge x y) := by
  fin_cases x <;> fin_cases y <;> decide

lemma mem_b1Candidates_iff (x y : Fin 3) (z : OLEdge 3 3 2) :
    z ∈ b1Candidates x y ↔ ∃ a : B1Index, b1CandidateEdge x y a = z := by
  rw [b1Candidates_eq_image]
  simp

def b1StarHoriz (x y : Fin 3) (z0 : Fin 2) : Finset (OLEdge 3 3 2) :=
  {olEX x y z0, olEX (olPrevX x) y z0, olEY x y z0,
   olEY x (olPrevY y) z0}

/-- The explicit vertex-star edge set. -/
def vertexStarSet (x y : Fin 3) (z0 : Fin 2) : Finset (OLEdge 3 3 2) :=
  b1StarHoriz x y z0 ∪ {zEdge (x, y)}

lemma b1Faces_card : ∀ x y : Fin 3, (b1Faces x y).card = 4 := by
  decide

lemma qFacesOf_singleton_eq : ∀ x y : Fin 3,
    qFacesOf ({(x, y)} : Finset (Fin 3 × Fin 3)) = b1Faces x y := by
  decide

lemma b1CandidateEdge_injective : ∀ x y : Fin 3,
    Function.Injective (b1CandidateEdge x y) := by
  intro x y a b h
  fin_cases x <;> fin_cases y <;>
    rcases a with ⟨a1, a2, a3⟩ <;> rcases b with ⟨b1, b2, b3⟩ <;>
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
    simp [b1CandidateEdge, olPrevX, olPrevY, olEX, olEY] at h ⊢

lemma horizontal_mem_FXZ (x y : Fin 3) (e : OLEdge 3 3 2)
    (he : e ∈ olFaceBoundary (olFXZ x y (0 : Fin (2 - 1))))
    (hz : isZ e = false) : e ∈ b1Candidates x y := by
  fin_cases x <;> fin_cases y <;> fin_cases e <;>
    simp [b1Candidates, isZ, olFaceBoundary, olFXZ, olPrevX, olPrevY,
      olEX, olEY, olEZ] at he hz ⊢

lemma horizontal_mem_FXZ_prev (x y : Fin 3) (e : OLEdge 3 3 2)
    (he : e ∈ olFaceBoundary (olFXZ (olPrevX x) y (0 : Fin (2 - 1))))
    (hz : isZ e = false) : e ∈ b1Candidates x y := by
  fin_cases x <;> fin_cases y <;> fin_cases e <;>
    simp [b1Candidates, isZ, olFaceBoundary, olFXZ, olPrevX, olPrevY,
      olEX, olEY, olEZ] at he hz ⊢

lemma horizontal_mem_FYZ (x y : Fin 3) (e : OLEdge 3 3 2)
    (he : e ∈ olFaceBoundary (olFYZ x y (0 : Fin (2 - 1))))
    (hz : isZ e = false) : e ∈ b1Candidates x y := by
  fin_cases x <;> fin_cases y <;> fin_cases e <;>
    simp [b1Candidates, isZ, olFaceBoundary, olFYZ, olPrevX, olPrevY,
      olEX, olEY, olEZ] at he hz ⊢

lemma horizontal_mem_FYZ_prev (x y : Fin 3) (e : OLEdge 3 3 2)
    (he : e ∈ olFaceBoundary (olFYZ x (olPrevY y) (0 : Fin (2 - 1))))
    (hz : isZ e = false) : e ∈ b1Candidates x y := by
  fin_cases x <;> fin_cases y <;> fin_cases e <;>
    simp [b1Candidates, isZ, olFaceBoundary, olFYZ, olPrevX, olPrevY,
      olEX, olEY, olEZ] at he hz ⊢

/-- Finite b=1 core: an indicator with the unique z-edge and four horizontal
edges from the eight candidates has zero syndrome only at one common layer. -/
lemma b1_candidate_core :
    ∀ x y : Fin 3, ∀ s : Finset B1Index, s.card = 4 →
      (∀ f : OLFace 3 3 2,
        (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec
          (fun e => if e = zEdge (x, y) ∨
            e ∈ s.image (b1CandidateEdge x y) then 1 else 0) f = 0) →
      ∃ z0 : Fin 2, s.image (b1CandidateEdge x y) = b1StarHoriz x y z0 := by
  intro x y
  -- Check each fixed coordinate separately to bound kernel memory.
  fin_cases x <;> fin_cases y <;> as_aux_lemma => decide



lemma b1_horizontalSupport_card (v : OLEdge 3 3 2 → ZMod 2)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5)
    (hb : (zSupport v).card = 1) :
    (horizontalSupport v).card = 4 := by
  have hsupp : (support v).card = 5 := support_card_eq_weight v hw
  have hunion := congrArg Finset.card (support_eq_union v)
  rw [Finset.card_union_of_disjoint (image_zSupport_disjoint_horizontal v),
    Finset.card_image_of_injective _ zEdge_injective, hb] at hunion
  rw [hsupp] at hunion
  omega

/-- A weight-five kernel vector with a unique z-edge has a vertex-star
support. -/
theorem no_weight_five_b_one_star (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (_hne : v ≠ 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5)
    (hcard : (zSupport v).card = 1) :
    ∃ x y : Fin 3, ∃ z0 : Fin 2, support v = vertexStarSet x y z0 := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  rcases p with ⟨x, y⟩
  have hzs : zSupport v = {(x, y)} := hp
  have hh : (horizontalSupport v).card = 4 :=
    b1_horizontalSupport_card v hw hcard
  let q := qFacesOf (zSupport v)
  have hqeq : q = b1Faces x y := by
    dsimp [q]
    rw [hzs]
    exact qFacesOf_singleton_eq x y
  have hex : ∀ f : {f // f ∈ b1Faces x y},
      ∃ e, e ∈ horizontalSupport v ∧ e ∈ olFaceBoundary f.1 := by
    intro f
    have hfq : f.1 ∈ q := by
      rw [hqeq]
      exact f.2
    exact exists_horizontal_of_zCountFace_one v hker f.1
      (Finset.mem_filter.mp hfq).2.2
  let e : {f // f ∈ b1Faces x y} → OLEdge 3 3 2 :=
    fun f => Classical.choose (hex f)
  have he_mem : ∀ f : {f // f ∈ b1Faces x y},
      e f ∈ horizontalSupport v ∧ e f ∈ olFaceBoundary f.1 :=
    fun f => Classical.choose_spec (hex f)
  have he_inj : Function.Injective e := by
    intro f g hfg
    have hfq : f.1 ∈ q := by rw [hqeq]; exact f.2
    have hgq : g.1 ∈ q := by rw [hqeq]; exact g.2
    have hfmem : f.1 ∈ (Finset.univ.filter (fun a : OLFace 3 3 2 =>
        isVertical a = true ∧ e f ∈ olFaceBoundary a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Finset.mem_filter.mp hfq).2.1
      · exact (he_mem f).2
    have hgmem : g.1 ∈ (Finset.univ.filter (fun a : OLFace 3 3 2 =>
        isVertical a = true ∧ e f ∈ olFaceBoundary a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Finset.mem_filter.mp hgq).2.1
      · simpa [hfg] using (he_mem g).2
    have hz : isZ (e f) = false :=
      (Finset.mem_filter.mp (he_mem f).1).2.2
    have huniq := horizontal_vertical_face_unique (e f) hz
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp huniq
    have hfa : f.1 = a := by
      have := hfmem
      rw [ha] at this
      simpa using this
    have hga : g.1 = a := by
      have := hgmem
      rw [ha] at this
      simpa using this
    exact Subtype.ext (hfa.trans hga.symm)
  let E : Finset (OLEdge 3 3 2) := (b1Faces x y).attach.image e
  have hEcard : E.card = 4 := by
    simp [E, Finset.card_image_of_injective _ he_inj, b1Faces_card x y]
  have hEsub : E ⊆ horizontalSupport v := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
    exact (he_mem f).1
  have hEeq : E = horizontalSupport v := by
    apply Finset.eq_of_subset_of_card_le hEsub
    rw [hEcard, hh]
  have hsub : horizontalSupport v ⊆ b1Candidates x y := by
    intro z hz
    have hzE : z ∈ E := by rw [hEeq]; exact hz
    rcases Finset.mem_image.mp hzE with ⟨f, hf, rfl⟩
    have hb : e f ∈ olFaceBoundary f.1 := (he_mem f).2
    have hzis : isZ (e f) = false :=
      (Finset.mem_filter.mp (he_mem f).1).2.2
    have hfmem : f.1 = olFXZ x y (0 : Fin (2 - 1)) ∨
        f.1 = olFXZ (olPrevX x) y (0 : Fin (2 - 1)) ∨
        f.1 = olFYZ x y (0 : Fin (2 - 1)) ∨
        f.1 = olFYZ x (olPrevY y) (0 : Fin (2 - 1)) := by
      have hmem := f.2
      simp only [b1Faces, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    rcases hfmem with h1 | h2 | h3 | h4
    · rw [h1] at hb
      exact horizontal_mem_FXZ x y (e f) hb hzis
    · rw [h2] at hb
      exact horizontal_mem_FXZ_prev x y (e f) hb hzis
    · rw [h3] at hb
      exact horizontal_mem_FYZ x y (e f) hb hzis
    · rw [h4] at hb
      exact horizontal_mem_FYZ_prev x y (e f) hb hzis
  let s : Finset B1Index :=
    Finset.univ.filter (fun a => b1CandidateEdge x y a ∈ horizontalSupport v)
  have hsim : s.image (b1CandidateEdge x y) = horizontalSupport v := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨a, ha, haz⟩
      rw [← haz]
      exact (Finset.mem_filter.mp ha).2
    · intro hz
      have hcand : z ∈ b1Candidates x y := hsub hz
      rcases (mem_b1Candidates_iff x y z).mp hcand with ⟨a, haz⟩
      exact Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [haz] using hz⟩, haz⟩
  have hscard : s.card = 4 := by
    have hc := congrArg Finset.card hsim
    rw [Finset.card_image_of_injective _ (b1CandidateEdge_injective x y), hh] at hc
    exact hc
  have hvind : v = fun e => if e ∈ support v then 1 else 0 := by
    funext z
    by_cases hz : z ∈ support v
    · have hvne : v z ≠ 0 := (Finset.mem_filter.mp hz).2
      rcases ol_zmod_eq_zero_or_one (v z) with h0 | h1
      · exact False.elim (hvne h0)
      · simp [hz, h1]
    · have hv0 : v z = 0 := by
        by_contra h
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hz, hv0]
  have hsupp_eq : support v = {zEdge (x, y)} ∪ s.image (b1CandidateEdge x y) := by
    rw [support_eq_union, hzs, hsim]
    simp [zEdge]
  have hker_core : ∀ f : OLFace 3 3 2,
      (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec
        (fun e => if e = zEdge (x, y) ∨ e ∈ s.image (b1CandidateEdge x y)
          then 1 else 0) f = 0 := by
    intro f
    have hv_eq : v = (fun e => if e = zEdge (x, y) ∨
        e ∈ s.image (b1CandidateEdge x y) then 1 else 0) := by
      rw [hvind]
      funext z
      have hmem : z ∈ support v ↔ z = zEdge (x, y) ∨
          z ∈ s.image (b1CandidateEdge x y) := by
        rw [hsupp_eq]
        simp [Finset.mem_union, Finset.mem_singleton]
      by_cases hz : z ∈ support v
      · have hz' : z = zEdge (x, y) ∨ z ∈ s.image (b1CandidateEdge x y) :=
          hmem.mp hz
        rw [if_pos hz, if_pos hz']
      · have hz' : ¬ (z = zEdge (x, y) ∨ z ∈ s.image (b1CandidateEdge x y)) :=
          fun h => hz (hmem.mpr h)
        rw [if_neg hz, if_neg hz']
    rw [hv_eq] at hker
    exact congrFun hker f
  obtain ⟨z0, hstar⟩ := b1_candidate_core x y s hscard hker_core
  refine ⟨x, y, z0, ?_⟩
  calc
    support v = {zEdge (x, y)} ∪ s.image (b1CandidateEdge x y) := hsupp_eq
    _ = {zEdge (x, y)} ∪ b1StarHoriz x y z0 := by rw [hstar]
    _ = vertexStarSet x y z0 := by
      simp [vertexStarSet, Finset.union_comm]


/-- A horizontal edge lies in three faces, a z-edge in four; this is the
parity input for the weight-five `b` count. -/
lemma faceSet332_card_parity :
    ∀ e : OLEdge 3 3 2,
      (Slab332WeightThree.faceSet332 e).card % 2 = if isZ e then 0 else 1 := by
  intro e
  fin_cases e <;> decide

/-- Double counting the incidences between the support and all faces. -/
lemma sum_faceSet_card_eq_sum_filter (v : OLEdge 3 3 2 → ZMod 2) :
    (∑ e ∈ support v, (Slab332WeightThree.faceSet332 e).card) =
      ∑ f : OLFace 3 3 2,
        ((support v).filter (fun e => f ∈ Slab332WeightThree.faceSet332 e)).card := by
  calc
    (∑ e ∈ support v, (Slab332WeightThree.faceSet332 e).card)
        = ∑ e ∈ support v,
            ∑ f : OLFace 3 3 2, (if f ∈ Slab332WeightThree.faceSet332 e then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.card_eq_sum_ite (Finset.subset_univ (Slab332WeightThree.faceSet332 e))]
    _ = ∑ f : OLFace 3 3 2,
          ∑ e ∈ support v, (if f ∈ Slab332WeightThree.faceSet332 e then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ f : OLFace 3 3 2,
          ((support v).filter (fun e => f ∈ Slab332WeightThree.faceSet332 e)).card := by
          apply Finset.sum_congr rfl
          intro f hf
          simp [Finset.sum_boole]

lemma horizontalSupport_eq_support_filter (v : OLEdge 3 3 2 → ZMod 2) :
    horizontalSupport v = (support v).filter (fun e => isZ e = false) := by
  ext e
  simp [support, horizontalSupport, and_assoc]

lemma support_zOnlyVec (s : Finset (Fin 3 × Fin 3)) :
    support (zOnlyVec s) = s.image zEdge := by
  ext e
  unfold support zOnlyVec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : e ∈ s.image zEdge <;> simp [he]

lemma zOnlyVec_zero_one (s : Finset (Fin 3 × Fin 3)) :
    ∀ e, zOnlyVec s e = 0 ∨ zOnlyVec s e = 1 := by
  intro e
  by_cases he : e ∈ s.image zEdge <;> simp [zOnlyVec, he]

lemma vertexStarVec_zero_one (x y : Fin 3) (z : Fin 2) :
    ∀ e, vertexStarVec x y z e = 0 ∨ vertexStarVec x y z e = 1 := by
  intro e
  unfold vertexStarVec olHx
  split <;> simp

lemma vertexStarVec_support_eq (x y : Fin 3) (z : Fin 2) :
    support (vertexStarVec x y z) = vertexStarSet x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Two 0/1 vectors with the same support are equal. -/
lemma eq_of_support_eq_zero_one (f g : OLEdge 3 3 2 → ZMod 2)
    (hs : support f = support g)
    (hf : ∀ e, f e = 0 ∨ f e = 1)
    (hg : ∀ e, g e = 0 ∨ g e = 1) : f = g := by
  funext e
  by_cases he : e ∈ support f
  · have hfne : f e ≠ 0 := (Finset.mem_filter.mp he).2
    have hge : e ∈ support g := by rw [← hs]; exact he
    have hgne : g e ≠ 0 := (Finset.mem_filter.mp hge).2
    rcases hf e with hf0 | hf1
    · exact False.elim (hfne hf0)
    · rcases hg e with hg0 | hg1
      · exact False.elim (hgne hg0)
      · rw [hf1, hg1]
  · have hf0 : f e = 0 := by
      by_contra h
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hg0 : g e = 0 := by
      by_contra h
      have hge : e ∈ support g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact he (by rw [hs]; exact hge)
    rw [hf0, hg0]

/-- The z-support size of a weight-five kernel vector is odd and at most five. -/
lemma weight_five_zSupport_cases (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5) :
    (zSupport v).card = 1 ∨ (zSupport v).card = 3 ∨
      (zSupport v).card = 5 := by
  let b := (zSupport v).card
  let a := (horizontalSupport v).card
  have hsupp : (support v).card = 5 := support_card_eq_weight v hw
  have hpartition : 5 = b + a := by
    have h := congrArg Finset.card (support_eq_union v)
    rw [Finset.card_union_of_disjoint (image_zSupport_disjoint_horizontal v),
      Finset.card_image_of_injective _ zEdge_injective, hsupp] at h
    simpa [b, a] using h
  have hEvenTerm : ∀ f : OLFace 3 3 2,
      Even ((support v).filter (fun e => f ∈ Slab332WeightThree.faceSet332 e)).card := by
    intro f
    simpa [support, SlabWeightFourStructural.support] using
      SlabWeightFourStructural.support_even v hker f
  have hEvenSum : Even (∑ e ∈ support v, (Slab332WeightThree.faceSet332 e).card) := by
    rw [sum_faceSet_card_eq_sum_filter]
    exact Finset.even_sum (fun f => ((support v).filter
      (fun e => f ∈ Slab332WeightThree.faceSet332 e)).card)
      (fun f _ => hEvenTerm f)
  have hsum_mod : (∑ e ∈ support v, (Slab332WeightThree.faceSet332 e).card) % 2 = a % 2 := by
    rw [Finset.sum_nat_mod]
    have hcongr : ∀ e ∈ support v,
        (Slab332WeightThree.faceSet332 e).card % 2 = (if isZ e then 0 else 1) := by
      intro e he
      exact faceSet332_card_parity e
    rw [Finset.sum_congr rfl hcongr]
    have hterm : ∀ e : OLEdge 3 3 2,
        (if isZ e then 0 else 1) = (if isZ e = false then 1 else 0) := by
      intro e
      cases h : isZ e <;> simp [h]
    rw [Finset.sum_congr rfl (fun e _ => hterm e)]
    rw [Finset.sum_boole (R:=Nat)]
    change ((support v).filter (fun e => isZ e = false)).card % 2 = a % 2
    rw [← horizontalSupport_eq_support_filter]
  have hEvenA : Even a := by
    rw [Nat.even_iff]
    rw [← hsum_mod]
    exact Nat.even_iff.mp hEvenSum
  have hble : b ≤ 5 := by omega
  rcases hEvenA with ⟨k, hk⟩
  change (zSupport v).card = 1 ∨ (zSupport v).card = 3 ∨
      (zSupport v).card = 5
  omega


lemma horizontalSupport_card_eq_weight_sub (v : OLEdge 3 3 2 → ZMod 2)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5) :
    (horizontalSupport v).card = 5 - (zSupport v).card := by
  have hsupp : (support v).card = 5 := support_card_eq_weight v hw
  have hunion := congrArg Finset.card (support_eq_union v)
  rw [Finset.card_union_of_disjoint (image_zSupport_disjoint_horizontal v),
    Finset.card_image_of_injective _ zEdge_injective, hsupp] at hunion
  omega

/-- Every weight-five kernel vector lies in the `Hx` row space. -/
theorem weight_five_kernel_mem_range (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5) :
    v ∈ LinearMap.range (Matrix.mulVecLin
      (Matrix.transpose (olHx (Lx:=3) (Ly:=3) (Lz:=2)))) := by
  have hcases := weight_five_zSupport_cases v hker hw
  rcases hcases with hb1 | hb3 | hb5
  · obtain ⟨x, y, z0, hsupp_star⟩ :=
      no_weight_five_b_one_star v hker hne hw hb1
    have hveq : v = vertexStarVec x y z0 := by
      apply eq_of_support_eq_zero_one
      · rw [hsupp_star, vertexStarVec_support_eq]
      · exact fun e => ol_zmod_eq_zero_or_one (v e)
      · exact vertexStarVec_zero_one x y z0
    have hmem := vertexStar_mem_hx_rowspace x y z0
    simpa [hveq] using hmem
  · exact False.elim (no_weight_five_b_three v hker hne hw hb3)
  · have hh0 : (horizontalSupport v).card = 0 := by
      rw [horizontalSupport_card_eq_weight_sub v hw, hb5]
    have hempty : horizontalSupport v = ∅ := Finset.card_eq_zero.mp hh0
    have hsupp_z : support v = (zSupport v).image zEdge := by
      rw [support_eq_union, hempty, Finset.union_empty]
    have hvz : v = zOnlyVec (zSupport v) := by
      apply eq_of_support_eq_zero_one
      · rw [hsupp_z, support_zOnlyVec]
      · exact fun e => ol_zmod_eq_zero_or_one (v e)
      · exact zOnlyVec_zero_one (zSupport v)
    have hz0 : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec
        (zOnlyVec (zSupport v)) = 0 := by
      rw [← hvz]
      exact hker
    exact False.elim (no_five_zOnly_kernel (zSupport v) hb5 hz0)

/-- Logical `dX >= 6` on the fixed `3 x 3 x 2` slab. -/
theorem slab_3_3_2_dX_ge_six (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0)
    (hnot : v ∉ LinearMap.range (Matrix.mulVecLin
      (Matrix.transpose (olHx (Lx:=3) (Ly:=3) (Lz:=2))))) :
    6 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v := by
  have h5 := SlabWeightFourStructural.slab_3_3_2_dX_ge_five v hker hne
  by_contra hlt
  have hle : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v ≤ 5 := by omega
  have hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 5 := by omega
  exact hnot (weight_five_kernel_mem_range v hker hne hw)


/-- A weight-six logical X witness on the fixed `3 x 3 x 2` slab. -/
def w6support : Finset (OLEdge 3 3 2) :=
  {olEY (0 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEY (1 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEY (2 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEY (0 : Fin 3) (1 : Fin 3) (1 : Fin 2),
   olEY (1 : Fin 3) (1 : Fin 3) (1 : Fin 2),
   olEY (2 : Fin 3) (1 : Fin 3) (1 : Fin 2)}

def w6vec : OLEdge 3 3 2 → ZMod 2 :=
  fun e => if e ∈ w6support then 1 else 0

/-- A dual vector in `ker(Hx)` that has odd overlap with `w6vec`. -/
def w6dualSupport : Finset (OLEdge 3 3 2) :=
  {olEY (0 : Fin 3) (0 : Fin 3) (0 : Fin 2),
   olEY (0 : Fin 3) (1 : Fin 3) (0 : Fin 2),
   olEY (0 : Fin 3) (2 : Fin 3) (0 : Fin 2)}

def w6dual : OLEdge 3 3 2 → ZMod 2 :=
  fun e => if e ∈ w6dualSupport then 1 else 0

lemma w6_kernel :
    (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec w6vec = 0 := by
  decide

lemma w6_weight :
    olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) w6vec = 6 := by
  decide

lemma w6dual_kernel :
    (olHx (Lx:=3) (Ly:=3) (Lz:=2)).mulVec w6dual = 0 := by
  decide

lemma w6dual_dot :
    dotProduct w6vec w6dual = 1 := by
  decide

theorem slab_3_3_2_has_weight_six_logical :
    ∃ v : OLEdge 3 3 2 → ZMod 2,
      (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0 ∧ v ≠ 0 ∧
      v ∉ LinearMap.range (Matrix.mulVecLin
        (Matrix.transpose (olHx (Lx:=3) (Ly:=3) (Lz:=2)))) ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 6 := by
  refine ⟨w6vec, w6_kernel, ?_, ?_, w6_weight⟩
  · intro h0
    have hw := w6_weight
    rw [h0] at hw
    simp [olBitWeight] at hw
  · intro hx
    have hzero := olDot_eq_zero_of_mem_range_transpose
      (olHx (Lx:=3) (Ly:=3) (Lz:=2)) hx w6dual_kernel
    rw [w6dual_dot] at hzero
    norm_num at hzero

end SlabWeightFive
end QecReproduction
