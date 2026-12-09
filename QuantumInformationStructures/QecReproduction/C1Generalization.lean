module

/-
# C1 generalization: `dX >= 6` for `Lx x Ly x 2`

This file proves the general `Lz = 2` slab theorem
`slab_LxLy2_dX_ge_six`: for all `Lx, Ly >= 3`, every nonzero logical X operator
in `ker(Hz)` outside the `Hx` row space has weight at least six.  The proof
combines the parameter-free support/decomposition with sublemmas A, B, C, D,
and E: a weight-five `ker(Hz)` vector has 1, 3, or 5 z-support edges, cannot be
supported only on z-edges, cannot have exactly three z-support edges, the
one-z-edge case is classified as a vertex star, and every general vertex-star
vector lies in the `Hx` row space.  This is a general-size theorem for the
`Lz = 2` family, not an exact-distance, decoder, or circuit-level result.
Finite-size evidence beyond the proof is recorded in
the source slab distance table.

## What is fixed-size in `SlabWeightFive.lean`

The existing proof of `slab_3_3_2_dX_ge_six` is assembled from pieces with
different degrees of parameter dependence:

* `zEdge`, `zSupport`, `horizontalSupport`, `support`, `zBoundary` and the
  vertex-star classification are written for `OLEdge 3 3 2`;
* `zBoundary_three_ge_four` and `zBoundary_one` are finite `decide` checks on
  `Fin 3 x Fin 3`;
* `no_weight_five_b_three` uses the fixed `3 x 3` boundary count
  (`b3_qFaceCount_ge_six`) and the fixed `b = 3` face bound;
* `no_weight_five_b_one_star` uses the finite `b1_candidate_core` over
  `9 x 16` layer choices;
* `no_five_zOnly_kernel` is a finite `decide` check, and
  `slab_3_3_2_dX_ge_six` also imports the fixed weight-four bound
  `SlabWeightFourStructural.slab_3_3_2_dX_ge_five`.

## What is already parameterized

`SlabWeightFourGeneral.lean` already treats arbitrary `Lx, Ly >= 3` with
`Lz = 2`: it proves the exact face degree of horizontal edges, the cofacial
criteria, `no_weight_four_ker`, and `slab_lz2_dX_ge_five`.  This is the natural
base for option (b), `Lx x Ly x 2` with `dX >= 6`.

For option (a), `3 x 3 x Lz`, the interior horizontal-edge degree-four regime
(`Lz >= 3`) is not the same as the fixed `Lz = 2` degree-three regime;
`SlabWeightFourGeneralLz.lean` provides a separate weight-four treatment, but
the weight-five classification is still open.

## What remains beyond the `Lz = 2` theorem

For `Lx x Ly x 2`, the weight-five cases are now all handled:

* `b = 1`: classified by `no_weight_five_b_one_star_LxLy2` as a vertex star,
  and that star lies in the `Hx` row space by sublemma E;
* `b = 3`: ruled out by `no_weight_five_b_three_LxLy2`, using the vertical-face
  count and horizontal-face uniqueness;
* `b = 5`: ruled out by `no_weight_five_zOnly_LxLy2`, using face equations and
  connectivity of the periodic base grid (no finite `decide`).

The `3 x 3 x Lz` route additionally needs the `Lz >= 3` degree-four case and is
not covered here.  Exact distances, decoders, and circuit-level fault tolerance
are also outside this file.

## Proved here

`edgeSupport`, `zSupport`, `horizontalSupport`, the exact partition
`edgeSupport = zSupport ∪ horizontalSupport`, and the resulting weight-five
bound `zSupport.card <= 5`.  These are dimension-generic for `Lz = 2` and are
the first reusable piece of the weight-five classification.

Sublemma A is proved as `weight_five_zSupport_cases_LxLy2`: for `Lz = 2`,
`faceSet_EZ_card_Lz2` shows a z-edge has exactly four incident faces while
`faceSet_EX_card`/`faceSet_EY_card` give three for horizontal edges.  The
parity lemma `faceSet_card_parity_Lz2` and the double counting lemma
`sum_faceSet_card_eq_sum_filter_LxLy2`, together with `support_even`, imply
that the horizontal support count is even; weight five then leaves 1, 3, or
5 z-edges.

Sublemma B is also proved: `zOnly_x_neighbor_eq` and `zOnly_y_neighbor_eq`
extract equality of z-coefficients from the `FXZ`/`FYZ` face equations, and
`zVal_x_eq`/`zVal_y_eq` propagate that equality across the periodic base grid.
Consequently `no_weight_five_zOnly_LxLy2` excludes a weight-five z-only
kernel vector for all `Lx, Ly >= 3`.

Sublemma C is proved as `no_weight_five_b_three_LxLy2`: with exactly three
z-support edges, `qFaces_card_ge_six` finds at least six vertical faces
containing exactly one such edge; `exists_horizontal_of_qFace` gives each a
horizontal support edge, while `horizontalVerticalFaceFilter_card` shows a
horizontal edge lies in only one vertical face.  This contradicts the exactly
two horizontal support edges forced by weight five.

Sublemma D is proved as `no_weight_five_b_one_star_LxLy2`: the unique z-edge
gives `(x,y)`, the horizontal support has exactly four edges, and the four
star faces plus horizontal-face parity force those four edges to lie in one
common layer.  The finish is `edgeSupport = vertexStarSet x y z0`.

Sublemma E is proved as `vertexStar_mem_hx_rowspace_LxLy2`: `vertexStarSet`
is the four-edge horizontal star plus the unique z-edge, and `vertexStarVec` is
the corresponding `olHx` row.  Taking the standard basis coefficient at
`(x,y,z0)` and transposing `olHx` gives the required row-space certificate for
all `Lx, Ly >= 3`.

Finally, `slab_LxLy2_dX_ge_six` assembles the lower weight bound with the
weight-five classification.  A contradiction at weight at most five is ruled
out by B/C/D/E; hence every nonzero logical X operator has weight at least six
for every `Lx, Ly >= 3`.

No `sorry` or axiom is used.  The single-module Lean 4.35 build of this file
passes locally; full CI remains the authoritative check.
-/

public import QuantumInformationStructures.QecReproduction.SlabWeightFive
public import QuantumInformationStructures.QecReproduction.SlabWeightFourGeneral
public import QuantumInformationStructures.QecReproduction.SlabZDistantThree

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace C1Generalization

open Matrix

/-- Whether an edge is a z-edge in the `Lz = 2` slab. -/
def isZ {Lx Ly : Nat} : OLEdge Lx Ly 2 → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr _) => true

/-- The full support of a vector, as a finite set of edges. -/
def edgeSupport {Lx Ly : Nat} (v : OLEdge Lx Ly 2 → ZMod 2) :
    Finset (OLEdge Lx Ly 2) :=
  Finset.univ.filter (fun e => v e ≠ 0)

/-- The z-edges in the support. -/
def zSupportEdges {Lx Ly : Nat} (v : OLEdge Lx Ly 2 → ZMod 2) :
    Finset (OLEdge Lx Ly 2) :=
  Finset.univ.filter (fun e => v e ≠ 0 ∧ isZ e = true)

/-- The horizontal (x/y) edges in the support. -/
def horizontalSupportEdges {Lx Ly : Nat} (v : OLEdge Lx Ly 2 → ZMod 2) :
    Finset (OLEdge Lx Ly 2) :=
  Finset.univ.filter (fun e => v e ≠ 0 ∧ isZ e = false)

/-- The support splits into z-edges and horizontal edges. -/
lemma edgeSupport_eq_z_union_horizontal {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    edgeSupport v = zSupportEdges v ∪ horizontalSupportEdges v := by
  classical
  ext e
  simp only [edgeSupport, zSupportEdges, horizontalSupportEdges,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hv
    by_cases hz : isZ e = true
    · exact Or.inl ⟨hv, hz⟩
    · have hf : isZ e = false := by
        cases hi : isZ e <;> simp_all
      exact Or.inr ⟨hv, hf⟩
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

/-- The two parts are disjoint. -/
lemma zSupportEdges_disjoint_horizontal {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    Disjoint (zSupportEdges v) (horizontalSupportEdges v) := by
  classical
  rw [Finset.disjoint_left]
  intro e hz hh
  have hz' : isZ e = true := (Finset.mem_filter.mp hz).2.2
  have hh' : isZ e = false := (Finset.mem_filter.mp hh).2.2
  rw [hz'] at hh'
  simp at hh'

/-- The full support cardinality is the sum of the two support parts. -/
lemma edgeSupport_card_eq_z_add_horizontal {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (edgeSupport v).card =
      (zSupportEdges v).card + (horizontalSupportEdges v).card := by
  rw [edgeSupport_eq_z_union_horizontal v,
    Finset.card_union_of_disjoint (zSupportEdges_disjoint_horizontal v)]

/-- `edgeSupport.card` is exactly the existing `olBitWeight`. -/
lemma edgeSupport_card_eq_weight {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (edgeSupport v).card =
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v := by
  simp [edgeSupport, olBitWeight]

/-- A weight-five vector has exactly five z/horizontal support edges in total. -/
lemma weight_five_support_decomposition {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5) :
    (zSupportEdges v).card + (horizontalSupportEdges v).card = 5 := by
  have h := edgeSupport_card_eq_z_add_horizontal v
  rw [edgeSupport_card_eq_weight v, hw] at h
  exact h.symm

/-- In particular, a weight-five support has at most five z-edges. -/
lemma weight_five_zSupport_card_le_five {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5) :
    (zSupportEdges v).card ≤ 5 := by
  have h := weight_five_support_decomposition v hw
  omega

/-- The z-support is no larger than the total support. -/
lemma zSupportEdges_card_le_weight {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (zSupportEdges v).card ≤
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v := by
  calc
    (zSupportEdges v).card ≤ (edgeSupport v).card := by
      apply Finset.card_le_card
      rw [edgeSupport_eq_z_union_horizontal v]
      exact Finset.subset_union_left
    _ = olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v :=
      edgeSupport_card_eq_weight v

/-- A horizontal edge outside the support has zero coefficient. -/
lemma eq_zero_of_horizontalSupport_empty {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (h : horizontalSupportEdges v = ∅) {e : OLEdge Lx Ly 2}
    (he : isZ e = false) : v e = 0 := by
  by_contra hv
  have hm : e ∈ horizontalSupportEdges v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, he⟩
  rw [h] at hm
  simp at hm

/-- In a z-only kernel vector, z-coefficients on x-adjacent edges agree. -/
lemma zOnly_x_neighbor_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (_hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hz : horizontalSupportEdges v = ∅)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) :
    v (olEZ (olNextX x) y (0 : Fin (2 - 1))) =
      v (olEZ x y (0 : Fin (2 - 1))) := by
  have hface := congrFun hker (olFXZ x y (0 : Fin (2 - 1)))
  rw [SlabXDistantFour.hz_apply] at hface
  have hx0 : v (olEX x y (0 : Fin 2)) = 0 :=
    eq_zero_of_horizontalSupport_empty v hz (by simp [isZ, olEX, olEY])
  have hx1 : v (olEX x y (1 : Fin 2)) = 0 :=
    eq_zero_of_horizontalSupport_empty v hz (by simp [isZ, olEX, olEY])
  simp [olFXZ, olFaceBoundary, olZ, olZSucc, hx0] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX, olNextX_ne hx x])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX])] at hface
  simp [hx1] at hface
  -- expect hface : v (olEZ ...) + v (olEZ ...) = 0
  have hsum : v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
      v (olEZ x y (0 : Fin (2 - 1))) = 0 := by
    simpa [add_comm] using hface
  have hself : v (olEZ x y (0 : Fin (2 - 1))) +
      v (olEZ x y (0 : Fin (2 - 1))) = 0 := by
    simpa using (olZMod2_add_self (v (olEZ x y (0 : Fin (2 - 1)))))
  calc
    v (olEZ (olNextX x) y (0 : Fin (2 - 1)))
        = v (olEZ (olNextX x) y (0 : Fin (2 - 1))) + 0 := by simp
    _ = v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
        (v (olEZ x y (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) := by rw [hself]
    _ = (v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) +
          v (olEZ x y (0 : Fin (2 - 1))) := by ring
    _ = v (olEZ x y (0 : Fin (2 - 1))) := by rw [hsum]; simp


/-- In a z-only kernel vector, z-coefficients on y-adjacent edges agree. -/
lemma zOnly_y_neighbor_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (_hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hz : horizontalSupportEdges v = ∅)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) :
    v (olEZ x (olNextY y) (0 : Fin (2 - 1))) =
      v (olEZ x y (0 : Fin (2 - 1))) := by
  have hface := congrFun hker (olFYZ x y (0 : Fin (2 - 1)))
  rw [SlabXDistantFour.hz_apply] at hface
  have hy0 : v (olEY x y (0 : Fin 2)) = 0 :=
    eq_zero_of_horizontalSupport_empty v hz (by simp [isZ, olEX, olEY])
  have hy1 : v (olEY x y (1 : Fin 2)) = 0 :=
    eq_zero_of_horizontalSupport_empty v hz (by simp [isZ, olEX, olEY])
  simp [olFYZ, olFaceBoundary, olZ, olZSucc, hy0] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY, olNextY_ne hy y])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY])] at hface
  rw [hy1] at hface
  simp at hface
  have hsum : v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
      v (olEZ x y (0 : Fin (2 - 1))) = 0 := by
    simpa [add_comm] using hface
  have hself : v (olEZ x y (0 : Fin (2 - 1))) +
      v (olEZ x y (0 : Fin (2 - 1))) = 0 := by
    simpa using (olZMod2_add_self (v (olEZ x y (0 : Fin (2 - 1)))))
  calc
    v (olEZ x (olNextY y) (0 : Fin (2 - 1)))
        = v (olEZ x (olNextY y) (0 : Fin (2 - 1))) + 0 := by simp
    _ = v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
        (v (olEZ x y (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) := by rw [hself]
    _ = (v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) +
          v (olEZ x y (0 : Fin (2 - 1))) := by ring
    _ = v (olEZ x y (0 : Fin (2 - 1))) := by rw [hsum]; simp

/-- A z-only kernel vector has the same z-coefficient in every x-position. -/
lemma zVal_x_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hz : horizontalSupportEdges v = ∅)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) :
    v (olEZ x y (0 : Fin (2 - 1))) = v (olEZ 0 y (0 : Fin (2 - 1))) := by
  have h : ∀ n (hn : n < Lx),
      v (olEZ ⟨n, hn⟩ y (0 : Fin (2 - 1))) =
        v (olEZ 0 y (0 : Fin (2 - 1))) := by
    intro n
    induction n with
    | zero =>
        intro hn
        congr 1
    | succ n ih =>
        intro hn
        have hn' : n < Lx := by omega
        have hnext : olNextX (⟨n, hn'⟩ : Fin Lx) = ⟨n + 1, hn⟩ := by
          apply Fin.ext
          simp [olNextX, Nat.mod_eq_of_lt hn]
        have hstep := zOnly_x_neighbor_eq hx hy v hz hker
          (⟨n, hn'⟩ : Fin Lx) y
        rw [hnext] at hstep
        exact hstep.trans (ih hn')
  simpa using h x.val x.isLt

/-- A z-only kernel vector has the same z-coefficient in every y-position. -/
lemma zVal_y_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hz : horizontalSupportEdges v = ∅)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (y : Fin Ly) :
    v (olEZ 0 y (0 : Fin (2 - 1))) =
      v (olEZ 0 0 (0 : Fin (2 - 1))) := by
  have h : ∀ n (hn : n < Ly),
      v (olEZ 0 ⟨n, hn⟩ (0 : Fin (2 - 1))) =
        v (olEZ 0 0 (0 : Fin (2 - 1))) := by
    intro n
    induction n with
    | zero =>
        intro hn
        congr 1
    | succ n ih =>
        intro hn
        have hn' : n < Ly := by omega
        have hnext : olNextY (⟨n, hn'⟩ : Fin Ly) = ⟨n + 1, hn⟩ := by
          apply Fin.ext
          simp [olNextY, Nat.mod_eq_of_lt hn]
        have hstep := zOnly_y_neighbor_eq hx hy v hz hker
          (0 : Fin Lx) (⟨n, hn'⟩ : Fin Ly)
        rw [hnext] at hstep
        exact hstep.trans (ih hn')
  simpa using h y.val y.isLt

/-- Sublemma B of the C1 plan: for `Lx, Ly >= 3`, no weight-five
`ker(Hz)` vector can have all its support on z-edges.  The face equations make
the z-coefficients constant over the connected periodic grid; a nonzero
constant forces all `Lx * Ly >= 9` z-edges into the support, contradicting
weight five. -/
lemma no_weight_five_zOnly_LxLy2 {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    (hz : (horizontalSupportEdges v).card = 0) : False := by
  classical
  have hzcard : (zSupportEdges v).card = 5 := by
    have h := weight_five_support_decomposition v hw
    omega
  have hz_empty : horizontalSupportEdges v = ∅ := Finset.card_eq_zero.mp hz
  let c : ZMod 2 := v (olEZ (0 : Fin Lx) (0 : Fin Ly) (0 : Fin (2 - 1)))
  have hconst : ∀ (x : Fin Lx) (y : Fin Ly),
      v (olEZ x y (0 : Fin (2 - 1))) = c := by
    intro x y
    calc
      v (olEZ x y (0 : Fin (2 - 1)))
          = v (olEZ 0 y (0 : Fin (2 - 1))) :=
        zVal_x_eq hx hy v hz_empty hker x y
      _ = v (olEZ 0 0 (0 : Fin (2 - 1))) :=
        zVal_y_eq hx hy v hz_empty hker y
      _ = c := rfl
  have hc : c ≠ 0 := by
    intro hc0
    have hempty : zSupportEdges v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hvne : v e ≠ 0 := (Finset.mem_filter.mp he).2.1
      have hiz : isZ e = true := (Finset.mem_filter.mp he).2.2
      rcases e with ebase | (ebase | ez)
      · simp [isZ] at hiz
      · simp [isZ] at hiz
      · rcases ez with ⟨x, y, i⟩
        have hi : i = (0 : Fin (2 - 1)) := by
          apply Fin.ext
          omega
        have hzero : v (olEZ x y i) = 0 := by
          rw [hi, hconst x y, hc0]
        exact hvne hzero
    rw [hempty] at hzcard
    simp at hzcard
  let zEdge : Fin Lx × Fin Ly → OLEdge Lx Ly 2 :=
    fun p => olEZ p.1 p.2 (0 : Fin (2 - 1))
  have hzEdge_inj : Function.Injective zEdge := by
    intro p q hpq
    simpa [zEdge, olEZ, Prod.ext_iff] using hpq
  have hsubset : (Finset.univ.image zEdge) ⊆ zSupportEdges v := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hconst p.1 p.2]
      exact hc
    · simp [zEdge, isZ, olEZ]
  have hcardImage : (Finset.univ.image zEdge).card = Lx * Ly := by
    rw [Finset.card_image_of_injective _ hzEdge_inj]
    simp [zEdge]
  have hle : Lx * Ly ≤ (zSupportEdges v).card := by
    rw [← hcardImage]
    exact Finset.card_le_card hsubset
  have hge : 9 ≤ Lx * Ly := by nlinarith
  omega


/-- For `Lz = 2`, a z-edge lies only in the two adjacent `FXZ` and two
adjacent `FYZ` faces. -/
lemma faceSet_EZ_subset_Lz2 {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (2 - 1)) :
    ∀ f : OLFace Lx Ly 2,
      f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i) →
      f = olFXZ x y i ∨ f = olFXZ (olPrevX (Lx:=Lx) x) y i ∨
      f = olFYZ x y i ∨ f = olFYZ x (olPrevY (Ly:=Ly) y) i := by
  intro f hf
  rw [SlabFaceDegree.mem_faceSet] at hf
  rcases f with ⟨x', y', z'⟩ | ⟨x', y', i'⟩ | ⟨x', y', i'⟩
  · change olEZ x y i ∈ olFaceBoundary (olFXY x' y' z') at hf
    rw [SlabFaceIntersection.mem_olFXY_boundary] at hf
    simp [olEZ, olEX, olEY] at hf
  · change olEZ x y i ∈ olFaceBoundary (olFXZ x' y' i') at hf
    rw [SlabFaceIntersection.mem_olFXZ_boundary] at hf
    rcases hf with h | h | h | h
    · simp [olEZ, olEX] at h
    · have hc := (SlabFaceIntersection.olEZ_inj).mp h
      rcases hc with ⟨hx1, hy1, hi1⟩
      have hxprev : x' = olPrevX (Lx:=Lx) x := by
        have hp := congrArg (olPrevX (Lx:=Lx)) hx1.symm
        simpa [olPrevX_nextX hx x'] using hp
      right; left
      simp [olFXZ, hxprev, ← hy1, ← hi1]
    · simp [olEZ, olEX] at h
    · have hc := (SlabFaceIntersection.olEZ_inj).mp h
      rcases hc with ⟨hx1, hy1, hi1⟩
      left
      simp [olFXZ, ← hx1, ← hy1, ← hi1]
  · change olEZ x y i ∈ olFaceBoundary (olFYZ x' y' i') at hf
    rw [SlabFaceIntersection.mem_olFYZ_boundary] at hf
    rcases hf with h | h | h | h
    · simp [olEZ, olEY] at h
    · have hc := (SlabFaceIntersection.olEZ_inj).mp h
      rcases hc with ⟨hx1, hy1, hi1⟩
      have hyprev : y' = olPrevY (Ly:=Ly) y := by
        have hp := congrArg (olPrevY (Ly:=Ly)) hy1.symm
        simpa [olPrevY_nextY hy y'] using hp
      right; right; right
      simp [olFYZ, ← hx1, hyprev, ← hi1]
    · simp [olEZ, olEY] at h
    · have hc := (SlabFaceIntersection.olEZ_inj).mp h
      rcases hc with ⟨hx1, hy1, hi1⟩
      right; right; left
      simp [olFYZ, ← hx1, ← hy1, ← hi1]

/-- For `Lz = 2`, every z-edge lies in exactly four faces. -/
lemma faceSet_EZ_card_Lz2 {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (2 - 1)) :
    (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card = 4 := by
  let f1 : OLFace Lx Ly 2 := olFXZ x y i
  let f2 : OLFace Lx Ly 2 := olFXZ (olPrevX (Lx:=Lx) x) y i
  let f3 : OLFace Lx Ly 2 := olFYZ x y i
  let f4 : OLFace Lx Ly 2 := olFYZ x (olPrevY (Ly:=Ly) y) i
  have hsub : SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i) ⊆
      ({f1, f2, f3, f4} : Finset (OLFace Lx Ly 2)) := by
    intro f hf
    rcases faceSet_EZ_subset_Lz2 hx hy x y i f hf with rfl | rfl | rfl | rfl
    · simp [f1]
    · simp [f2]
    · simp [f3]
    · simp [f4]
  have hle : (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card ≤ 4 := by
    calc
      (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card
          ≤ ({f1, f2, f3, f4} : Finset (OLFace Lx Ly 2)).card :=
        Finset.card_le_card hsub
      _ ≤ 4 := Finset.card_le_four
  have hge := SlabWeightFourGeneral.faceSet_EZ_card_ge_four
    (Lx:=Lx) (Ly:=Ly) hx hy x y i
  omega


/-- For `Lz = 2`, horizontal edges have odd face degree 3 and z-edges have
even face degree 4. -/
lemma faceSet_card_parity_Lz2 {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) (e : OLEdge Lx Ly 2) :
    (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card % 2 =
      (if isZ e then 0 else 1) := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · change (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEX x y z)).card % 2 =
      (if isZ (olEX x y z) then 0 else 1)
    rw [SlabWeightFourGeneral.faceSet_EX_card (Lx:=Lx) (Ly:=Ly) hy x y z]
    norm_num [isZ, olEX]
  · change (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEY x y z)).card % 2 =
      (if isZ (olEY x y z) then 0 else 1)
    rw [SlabWeightFourGeneral.faceSet_EY_card (Lx:=Lx) (Ly:=Ly) hx x y z]
    norm_num [isZ, olEY]
  · change (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)).card % 2 =
      (if isZ (olEZ x y i) then 0 else 1)
    rw [faceSet_EZ_card_Lz2 (Lx:=Lx) (Ly:=Ly) hx hy x y i]
    norm_num [isZ, olEZ]

/-- Rewrite the horizontal support as a filter of the full support. -/
lemma horizontalSupportEdges_eq_edgeSupport_filter {Lx Ly : Nat}
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    horizontalSupportEdges v =
      (edgeSupport v).filter (fun e => isZ e = false) := by
  ext e
  simp [edgeSupport, horizontalSupportEdges, and_assoc]

/-- Double counting between support edges and incident faces. -/
lemma sum_faceSet_card_eq_sum_filter_LxLy2 {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (∑ e ∈ edgeSupport v,
        (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card) =
      ∑ f : OLFace Lx Ly 2,
        ((edgeSupport v).filter
          (fun e => f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card := by
  classical
  calc
    (∑ e ∈ edgeSupport v,
        (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card)
        = ∑ e ∈ edgeSupport v,
            ∑ f : OLFace Lx Ly 2,
              (if f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.card_eq_sum_ite
            (Finset.subset_univ
              (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e))]
    _ = ∑ f : OLFace Lx Ly 2,
          ∑ e ∈ edgeSupport v,
            (if f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ f : OLFace Lx Ly 2,
          ((edgeSupport v).filter
            (fun e => f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card := by
          apply Finset.sum_congr rfl
          intro f hf
          simp [Finset.sum_boole]

/-- Sublemma A of the C1 plan: a weight-five `ker(Hz)` vector has 1, 3, or 5
z-support edges.  The proof double-counts support-face incidences and uses only
the local face degrees 3 (horizontal) and 4 (z). -/
lemma weight_five_zSupport_cases_LxLy2 {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5) :
    (zSupportEdges v).card = 1 ∨ (zSupportEdges v).card = 3 ∨
      (zSupportEdges v).card = 5 := by
  classical
  let zc := (zSupportEdges v).card
  let hc := (horizontalSupportEdges v).card
  have hpart : zc + hc = 5 := by
    simpa [zc, hc] using weight_five_support_decomposition v hw
  have hEvenTerm : ∀ f : OLFace Lx Ly 2,
      Even ((edgeSupport v).filter
        (fun e => f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card := by
    intro f
    simpa [edgeSupport, SlabWeightFourGeneral.support] using
      SlabWeightFourGeneral.support_even (Lx:=Lx) (Ly:=Ly) v hker f
  have hEvenSum : Even (∑ e ∈ edgeSupport v,
      (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card) := by
    rw [sum_faceSet_card_eq_sum_filter_LxLy2 (Lx:=Lx) (Ly:=Ly) v]
    exact Finset.even_sum
      (fun f => ((edgeSupport v).filter
        (fun e => f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card)
      (fun f _ => hEvenTerm f)
  have hsum_mod : (∑ e ∈ edgeSupport v,
      (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card) % 2 = hc % 2 := by
    rw [Finset.sum_nat_mod]
    have hcongr : ∀ e ∈ edgeSupport v,
        (SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e).card % 2 =
          (if isZ e then 0 else 1) := by
      intro e he
      exact faceSet_card_parity_Lz2 hx hy e
    rw [Finset.sum_congr rfl hcongr]
    have hterm : ∀ e : OLEdge Lx Ly 2,
        (if isZ e then 0 else 1) = (if isZ e = false then 1 else 0) := by
      intro e
      cases h : isZ e <;> simp [h]
    rw [Finset.sum_congr rfl (fun e _ => hterm e)]
    rw [Finset.sum_boole (R:=Nat)]
    change ((edgeSupport v).filter (fun e => isZ e = false)).card % 2 = hc % 2
    rw [← horizontalSupportEdges_eq_edgeSupport_filter v]
  have hEvenH : Even hc := by
    rw [Nat.even_iff]
    rw [← hsum_mod]
    exact Nat.even_iff.mp hEvenSum
  have hzle : zc ≤ 5 := by omega
  rcases hEvenH with ⟨k, hk⟩
  change (zSupportEdges v).card = 1 ∨ (zSupportEdges v).card = 3 ∨
    (zSupportEdges v).card = 5
  omega


/-- Whether a face is vertical (`xz` or `yz`) in the `Lz = 2` slab. -/
def isVerticalFace {Lx Ly : Nat} : OLFace Lx Ly 2 → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- The number of z-support edges incident to a face. -/
noncomputable def zFaceCount {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) (f : OLFace Lx Ly 2) : Nat :=
  ((zSupportEdges v).filter (fun e => f ∈ SlabFaceDegree.faceSet e)).card

/-- Vertical faces incident to exactly one z-support edge. -/
noncomputable def qFaces {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    Finset (OLFace Lx Ly 2) :=
  Finset.univ.filter (fun f => isVerticalFace f = true ∧ zFaceCount v f = 1)

/-- Vertical faces incident to exactly two z-support edges. -/
noncomputable def q2Faces {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    Finset (OLFace Lx Ly 2) :=
  Finset.univ.filter (fun f => isVerticalFace f = true ∧ zFaceCount v f = 2)

lemma faceSet_EZ_vertical {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (2 - 1)) {f : OLFace Lx Ly 2}
    (hf : f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i)) :
    isVerticalFace f = true := by
  rcases faceSet_EZ_subset_Lz2 hx hy x y i f hf with rfl | rfl | rfl | rfl <;>
    simp [isVerticalFace, olFXZ, olFYZ]

lemma mem_zSupportEdges {Lx Ly : Nat} {v : OLEdge Lx Ly 2 → ZMod 2}
    {e : OLEdge Lx Ly 2} :
    e ∈ zSupportEdges v ↔ v e ≠ 0 ∧ isZ e = true := by
  simp [zSupportEdges]

lemma zFaceCount_le_two {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (_hx : 3 ≤ Lx) (_hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2) {f : OLFace Lx Ly 2}
    (hf : isVerticalFace f = true) : zFaceCount v f ≤ 2 := by
  classical
  rcases f with ⟨x, y, z⟩ | ⟨x, y, i⟩ | ⟨x, y, i⟩
  · simp [isVerticalFace] at hf
  · have hsub : (zSupportEdges v).filter
        (fun e => olFXZ x y i ∈ SlabFaceDegree.faceSet e) ⊆
        ({olEZ (olNextX x) y i, olEZ x y i} : Finset (OLEdge Lx Ly 2)) := by
      intro e he
      have hez : isZ e = true := (mem_zSupportEdges.mp (Finset.mem_filter.mp he).1).2
      have hfe : olFXZ x y i ∈ SlabFaceDegree.faceSet e :=
        (Finset.mem_filter.mp he).2
      have hb : e ∈ olFaceBoundary (olFXZ x y i) :=
        SlabFaceDegree.mem_faceSet.mp hfe
      rw [SlabFaceIntersection.mem_olFXZ_boundary] at hb
      rcases hb with h | h | h | h
      · subst e
        simp [isZ, olEX] at hez
      · subst e
        simp
      · subst e
        simp [isZ, olEX] at hez
      · subst e
        simp
    change ((zSupportEdges v).filter
      (fun e => olFXZ x y i ∈ SlabFaceDegree.faceSet e)).card ≤ 2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : (zSupportEdges v).filter
        (fun e => olFYZ x y i ∈ SlabFaceDegree.faceSet e) ⊆
        ({olEZ x (olNextY y) i, olEZ x y i} : Finset (OLEdge Lx Ly 2)) := by
      intro e he
      have hez : isZ e = true := (mem_zSupportEdges.mp (Finset.mem_filter.mp he).1).2
      have hfe : olFYZ x y i ∈ SlabFaceDegree.faceSet e :=
        (Finset.mem_filter.mp he).2
      have hb : e ∈ olFaceBoundary (olFYZ x y i) :=
        SlabFaceDegree.mem_faceSet.mp hfe
      rw [SlabFaceIntersection.mem_olFYZ_boundary] at hb
      rcases hb with h | h | h | h
      · subst e
        simp [isZ, olEY] at hez
      · subst e
        simp
      · subst e
        simp [isZ, olEY] at hez
      · subst e
        simp
    change ((zSupportEdges v).filter
      (fun e => olFYZ x y i ∈ SlabFaceDegree.faceSet e)).card ≤ 2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two


/-- At most three vertical faces can contain two of the three z-support edges. -/
lemma q2Faces_card_le_three {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hb : (zSupportEdges v).card = 3) : (q2Faces v).card ≤ 3 := by
  classical
  let pairOf : {f // f ∈ q2Faces v} → Finset (OLEdge Lx Ly 2) :=
    fun f => (zSupportEdges v).filter
      (fun e => f.1 ∈ SlabFaceDegree.faceSet e)
  have hpair_card : ∀ f : {f // f ∈ q2Faces v}, (pairOf f).card = 2 := by
    intro f
    have hf2 : zFaceCount v f.1 = 2 := (Finset.mem_filter.mp f.2).2.2
    simpa [pairOf, zFaceCount] using hf2
  have hpair_inj : Function.Injective pairOf := by
    intro f g hfg
    apply Subtype.ext
    by_contra hne
    have hfcard : (pairOf f).card = 2 := hpair_card f
    rcases Finset.card_eq_two.mp hfcard with ⟨e1, e2, he12, hpair_eq⟩
    have hpair_g_eq : pairOf g = {e1, e2} := by
      rw [← hfg, hpair_eq]
    have he1f : e1 ∈ pairOf f := by rw [hpair_eq]; simp
    have he1g : e1 ∈ pairOf g := by rw [hpair_g_eq]; simp
    have he2f : e2 ∈ pairOf f := by rw [hpair_eq]; simp
    have he2g : e2 ∈ pairOf g := by rw [hpair_g_eq]; simp
    have hb1f : e1 ∈ olFaceBoundary f.1 :=
      SlabFaceDegree.mem_faceSet.mp (Finset.mem_filter.mp he1f).2
    have hb1g : e1 ∈ olFaceBoundary g.1 :=
      SlabFaceDegree.mem_faceSet.mp (Finset.mem_filter.mp he1g).2
    have hb2f : e2 ∈ olFaceBoundary f.1 :=
      SlabFaceDegree.mem_faceSet.mp (Finset.mem_filter.mp he2f).2
    have hb2g : e2 ∈ olFaceBoundary g.1 :=
      SlabFaceDegree.mem_faceSet.mp (Finset.mem_filter.mp he2g).2
    have hmem : ({e1, e2} : Finset (OLEdge Lx Ly 2)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hb1f, hb1g⟩
      · exact Finset.mem_inter.mpr ⟨hb2f, hb2g⟩
    have hcard2 : ({e1, e2} : Finset (OLEdge Lx Ly 2)).card = 2 := by
      simp [he12]
    have hge : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      simpa [hcard2] using Finset.card_le_card hmem
    have hle := SlabWeightFourGeneral.face_inter_bound
      (Lx:=Lx) (Ly:=Ly) hx hy f.1 g.1 hne
    omega
  let pairImage : Finset (Finset (OLEdge Lx Ly 2)) :=
    (q2Faces v).attach.image pairOf
  have hcardImage : pairImage.card = (q2Faces v).card := by
    rw [Finset.card_image_of_injective _ hpair_inj]
    simp [pairImage]
  have hsub : pairImage ⊆ Finset.powersetCard 2 (zSupportEdges v) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset _ _, hpair_card f⟩
  have hle : (q2Faces v).card ≤
      (Finset.powersetCard 2 (zSupportEdges v)).card := by
    rw [← hcardImage]
    exact Finset.card_le_card hsub
  rw [Finset.card_powersetCard, hb] at hle
  norm_num at hle
  exact hle


/-- All vertical faces in the `Lz = 2` slab. -/
noncomputable def verticalFaces {Lx Ly : Nat} : Finset (OLFace Lx Ly 2) :=
  Finset.univ.filter (fun f => isVerticalFace f = true)

lemma verticalFaces_filter_faceSet_EZ_card {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (2 - 1)) :
    ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i))).card = 4 := by
  have hEq : ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i))) =
      SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i) := by
    ext f
    simp only [verticalFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hf⟩
      exact hf
    · intro hf
      exact ⟨faceSet_EZ_vertical hx hy x y i hf, hf⟩
  rw [hEq, faceSet_EZ_card_Lz2 (Lx:=Lx) (Ly:=Ly) hx hy x y i]

lemma verticalFaceFilter_card_of_isZ {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {e : OLEdge Lx Ly 2} (he : isZ e = true) :
    ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card = 4 := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · simp [isZ] at he
  · simp [isZ] at he
  · change ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEZ x y i))).card = 4
    exact verticalFaces_filter_faceSet_EZ_card (Lx:=Lx) (Ly:=Ly) hx hy x y i


lemma zFaceCount_eq_sum_ite {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) (f : OLFace Lx Ly 2) :
    zFaceCount v f =
      ∑ e ∈ zSupportEdges v,
        (if f ∈ SlabFaceDegree.faceSet
          (Lx:=Lx) (Ly:=Ly) (Lz:=2) e then 1 else 0) := by
  classical
  rw [zFaceCount, Finset.card_eq_sum_ite (Finset.filter_subset _ _)]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : f ∈ SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2) e
  · simp [h, he]
  · simp [h]

lemma sum_vertical_zFaceCount {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)), zFaceCount v f) =
      4 * (zSupportEdges v).card := by
  classical
  calc
    (∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)), zFaceCount v f)
        = ∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)),
            ∑ e ∈ zSupportEdges v,
              (if f ∈ SlabFaceDegree.faceSet
                (Lx:=Lx) (Ly:=Ly) (Lz:=2) e then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [zFaceCount_eq_sum_ite]
    _ = ∑ e ∈ zSupportEdges v,
          ∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)),
            (if f ∈ SlabFaceDegree.faceSet
              (Lx:=Lx) (Ly:=Ly) (Lz:=2) e then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ zSupportEdges v,
          ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
            (fun f => f ∈ SlabFaceDegree.faceSet
              (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card := by
          apply Finset.sum_congr rfl
          intro e he
          simp [Finset.sum_boole]
    _ = ∑ e ∈ zSupportEdges v, 4 := by
          apply Finset.sum_congr rfl
          intro e he
          exact verticalFaceFilter_card_of_isZ hx hy (mem_zSupportEdges.mp he).2
    _ = 4 * (zSupportEdges v).card := by
          simp [Nat.mul_comm]


lemma qFaces_subset_verticalFaces {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    qFaces v ⊆ verticalFaces (Lx:=Lx) (Ly:=Ly) := by
  intro f hf
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩

lemma q2Faces_subset_verticalFaces {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    q2Faces v ⊆ verticalFaces (Lx:=Lx) (Ly:=Ly) := by
  intro f hf
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩

lemma sum_vertical_zFaceCount_eq_q {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2) :
    (∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)), zFaceCount v f) =
      (qFaces v).card + 2 * (q2Faces v).card := by
  classical
  have hterm : ∀ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)),
      zFaceCount v f =
        (if f ∈ qFaces v then 1 else 0) +
          2 * (if f ∈ q2Faces v then 1 else 0) := by
    intro f hf
    have hfv : isVerticalFace f = true := (Finset.mem_filter.mp hf).2
    have hle : zFaceCount v f ≤ 2 := zFaceCount_le_two hx hy v hfv
    rcases (show zFaceCount v f = 0 ∨ zFaceCount v f = 1 ∨
        zFaceCount v f = 2 by omega) with h0 | h1 | h2
    · simp [qFaces, q2Faces, hfv, h0]
    · simp [qFaces, q2Faces, hfv, h1]
    · simp [qFaces, q2Faces, hfv, h2]
  rw [Finset.sum_congr rfl hterm]
  have hsum1 : (∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)),
      (if f ∈ qFaces v then 1 else 0)) = (qFaces v).card := by
    rw [Finset.card_eq_sum_ite (qFaces_subset_verticalFaces v)]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x ∈ qFaces v <;> simp [h]
  have hsum2 : (∑ f ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)),
      (if f ∈ q2Faces v then 1 else 0)) = (q2Faces v).card := by
    rw [Finset.card_eq_sum_ite (q2Faces_subset_verticalFaces v)]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x ∈ q2Faces v <;> simp [h]
  rw [Finset.sum_add_distrib, hsum1]
  congr 1
  rw [← Finset.mul_sum, hsum2]


/-- Three z-support edges force at least six vertical faces containing exactly one. -/
lemma qFaces_card_ge_six {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hb : (zSupportEdges v).card = 3) : 6 ≤ (qFaces v).card := by
  have hsum := sum_vertical_zFaceCount (Lx:=Lx) (Ly:=Ly) hx hy v
  have hqsum := sum_vertical_zFaceCount_eq_q (Lx:=Lx) (Ly:=Ly) hx hy v
  have hq2 := q2Faces_card_le_three (Lx:=Lx) (Ly:=Ly) hx hy v hb
  have hEq : (qFaces v).card + 2 * (q2Faces v).card = 12 := by
    rw [← hqsum, hsum, hb]
  omega


lemma qFaces_vertical {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {v : OLEdge Lx Ly 2 → ZMod 2} {f : OLFace Lx Ly 2}
    (hf : f ∈ qFaces v) : isVerticalFace f = true :=
  (Finset.mem_filter.mp hf).2.1

lemma qFaces_zFaceCount_one {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {v : OLEdge Lx Ly 2 → ZMod 2} {f : OLFace Lx Ly 2}
    (hf : f ∈ qFaces v) : zFaceCount v f = 1 :=
  (Finset.mem_filter.mp hf).2.2

lemma exists_horizontal_of_qFace {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {f : OLFace Lx Ly 2} (hf : f ∈ qFaces v) :
    ∃ e, e ∈ horizontalSupportEdges v ∧
      f ∈ SlabFaceDegree.faceSet e := by
  classical
  have hz : zFaceCount v f = 1 := qFaces_zFaceCount_one hf
  by_contra h
  have hh0 : (horizontalSupportEdges v).filter
      (fun e => f ∈ SlabFaceDegree.faceSet e) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he hfe
    exact h ⟨e, he, hfe⟩
  have hfilter : (edgeSupport v).filter
      (fun e => f ∈ SlabFaceDegree.faceSet e) =
      (zSupportEdges v).filter
        (fun e => f ∈ SlabFaceDegree.faceSet e) := by
    rw [edgeSupport_eq_z_union_horizontal, Finset.filter_union, hh0,
      Finset.union_empty]
  have hcard : ((edgeSupport v).filter
      (fun e => f ∈ SlabFaceDegree.faceSet e)).card = 1 := by
    rw [hfilter]
    simpa [zFaceCount] using hz
  have heven : Even (((edgeSupport v).filter
      (fun e => f ∈ SlabFaceDegree.faceSet e)).card) := by
    simpa [edgeSupport, SlabWeightFourGeneral.support] using
      SlabWeightFourGeneral.support_even (Lx:=Lx) (Ly:=Ly) v hker f
  rw [hcard] at heven
  norm_num at heven

/-- A horizontal edge belongs to exactly one vertical face. -/
lemma horizontalVerticalFaceFilter_card {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {e : OLEdge Lx Ly 2} (he : isZ e = false) :
    ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) e)).card = 1 := by
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · let f0 : OLFace Lx Ly 2 := olFXZ x y (olZInterval (Lz:=2) (by decide) z)
    have hfilter : ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun f => f ∈ SlabFaceDegree.faceSet
          (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEX x y z))) = {f0} := by
      ext f
      simp only [verticalFaces, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hvert, hfset⟩
        rcases SlabWeightFourGeneral.faceSet_EX_subset
          (Lx:=Lx) (Ly:=Ly) hy x y z f hfset with rfl | rfl | rfl
        · simp [isVerticalFace, olFXY] at hvert
        · simp [isVerticalFace, olFXY] at hvert
        · rfl
      · intro hf
        subst f
        exact ⟨by simp [f0, isVerticalFace, olFXZ],
          SlabFaceDegree.mem_faceSet.mpr
            (olEX_mem_olFXZ_interval (Lz:=2) (by decide) x y z)⟩
    change ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEX x y z))).card = 1
    rw [hfilter]
    simp
  · let f0 : OLFace Lx Ly 2 := olFYZ x y (olZInterval (Lz:=2) (by decide) z)
    have hfilter : ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun f => f ∈ SlabFaceDegree.faceSet
          (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEY x y z))) = {f0} := by
      ext f
      simp only [verticalFaces, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hvert, hfset⟩
        rcases SlabWeightFourGeneral.faceSet_EY_subset
          (Lx:=Lx) (Ly:=Ly) hx x y z f hfset with rfl | rfl | rfl
        · simp [isVerticalFace, olFXY] at hvert
        · simp [isVerticalFace, olFXY] at hvert
        · rfl
      · intro hf
        subst f
        exact ⟨by simp [f0, isVerticalFace, olFYZ],
          SlabFaceDegree.mem_faceSet.mpr
            (olEY_mem_olFYZ_interval (Lz:=2) (by decide) x y z)⟩
    change ((verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
      (fun f => f ∈ SlabFaceDegree.faceSet
        (Lx:=Lx) (Ly:=Ly) (Lz:=2) (olEY x y z))).card = 1
    rw [hfilter]
    simp
  · simp [isZ, olEZ] at he


lemma qFaces_card_le_horizontalSupport {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0) :
    (qFaces v).card ≤ (horizontalSupportEdges v).card := by
  classical
  let q := qFaces v
  have hex : ∀ f : {f // f ∈ q},
      ∃ e, e ∈ horizontalSupportEdges v ∧
        f.1 ∈ SlabFaceDegree.faceSet e := by
    intro f
    exact exists_horizontal_of_qFace v hker f.2
  let e : {f // f ∈ q} → OLEdge Lx Ly 2 :=
    fun f => Classical.choose (hex f)
  have he_mem : ∀ f : {f // f ∈ q},
      e f ∈ horizontalSupportEdges v ∧
        f.1 ∈ SlabFaceDegree.faceSet (e f) :=
    fun f => Classical.choose_spec (hex f)
  have he_inj : Function.Injective e := by
    intro f g hfg
    apply Subtype.ext
    have hz : isZ (e f) = false :=
      (Finset.mem_filter.mp (he_mem f).1).2.2
    have hcard := horizontalVerticalFaceFilter_card
      (Lx:=Lx) (Ly:=Ly) hx hy (e:=e f) hz
    have hfmem : f.1 ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun a => a ∈ SlabFaceDegree.faceSet (e f)) := by
      refine Finset.mem_filter.mpr ⟨?_, (he_mem f).2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, qFaces_vertical f.2⟩
    have hgmem : g.1 ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun a => a ∈ SlabFaceDegree.faceSet (e f)) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, qFaces_vertical g.2⟩
      · simpa [hfg] using (he_mem g).2
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hfa : f.1 = a := by
      have := hfmem
      rw [ha] at this
      simpa using this
    have hga : g.1 = a := by
      have := hgmem
      rw [ha] at this
      simpa using this
    exact hfa.trans hga.symm
  let E : Finset (OLEdge Lx Ly 2) := q.attach.image e
  have hEcard : E.card = q.card := by
    simp [E, Finset.card_image_of_injective _ he_inj]
  have hEsub : E ⊆ horizontalSupportEdges v := by
    intro x hxmem
    rcases Finset.mem_image.mp hxmem with ⟨f, hf, rfl⟩
    exact (he_mem f).1
  have hle := Finset.card_le_card hEsub
  rw [hEcard] at hle
  simpa [q] using hle

/-- Sublemma C of the C1 plan: weight five cannot have exactly three z-support
edges. -/
lemma no_weight_five_b_three_LxLy2 {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    (hb : (zSupportEdges v).card = 3) : False := by
  have hq6 : 6 ≤ (qFaces v).card :=
    qFaces_card_ge_six (Lx:=Lx) (Ly:=Ly) hx hy v hb
  have hqle : (qFaces v).card ≤ (horizontalSupportEdges v).card :=
    qFaces_card_le_horizontalSupport (Lx:=Lx) (Ly:=Ly) hx hy v hker
  have hpart := weight_five_support_decomposition v hw
  have hh2 : (horizontalSupportEdges v).card = 2 := by omega
  omega


def vertexStarSet (Lx Ly : Nat) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z0 : Fin 2) :
    Finset (OLEdge Lx Ly 2) :=
  {olEX x y z0, olEX (olPrevX (Lx:=Lx) x) y z0,
   olEY x y z0, olEY x (olPrevY (Ly:=Ly) y) z0,
   olEZ x y (0 : Fin (2 - 1))}

/-- The `Hx` row at vertex `(x,y,z0)`, which is the indicator of the general
vertex star. -/
def vertexStarVec (Lx Ly : Nat) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z0 : Fin 2) :
    OLEdge Lx Ly 2 → ZMod 2 :=
  fun e => (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2)) (x, y, z0) e

lemma vecMul_single_eq_row {m n : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m n (ZMod 2)} (w : m) :
    (fun v => if v = w then (1 : ZMod 2) else 0) ᵥ* A =
      fun e => A w e := by
  funext e
  rw [Matrix.vecMul_apply_eq_sum]
  simp

lemma vertexStar_mem_hx_rowspace_LxLy2 {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (_hx : 3 ≤ Lx) (_hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z0 : Fin 2) :
    vertexStarVec Lx Ly x y z0 ∈ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ) := by
  let coeff : OLVertex Lx Ly 2 → ZMod 2 :=
    fun v => if v = (x, y, z0) then 1 else 0
  refine ⟨coeff, ?_⟩
  change (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ *ᵥ coeff =
    vertexStarVec Lx Ly x y z0
  rw [← Matrix.vecMul_transpose (A := (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ) (x := coeff)]
  simp [Matrix.transpose_transpose, coeff, vertexStarVec, vecMul_single_eq_row]
  rfl


def starFaces (Lx Ly : Nat) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) : Finset (OLFace Lx Ly 2) :=
  {olFXZ x y (0 : Fin (2 - 1)),
   olFXZ (olPrevX (Lx:=Lx) x) y (0 : Fin (2 - 1)),
   olFYZ x y (0 : Fin (2 - 1)),
   olFYZ x (olPrevY (Ly:=Ly) y) (0 : Fin (2 - 1))}

/-- The four horizontal edges on a star face at layer `z`. -/
def starLayerCandidates (Lx Ly : Nat) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) : Finset (OLEdge Lx Ly 2) :=
  {olEX x y z, olEX (olPrevX (Lx:=Lx) x) y z,
   olEY x y z, olEY x (olPrevY (Ly:=Ly) y) z}

/-- The eight horizontal candidates on the four faces around a unique z-edge. -/
def starCandidates (Lx Ly : Nat) [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) : Finset (OLEdge Lx Ly 2) :=
  starLayerCandidates Lx Ly x y 0 ∪ starLayerCandidates Lx Ly x y 1

lemma unique_zSupport_edge {Lx Ly : Nat} [_neZeroLx : NeZero Lx] [_neZeroLy : NeZero Ly]
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hb : (zSupportEdges v).card = 1) :
    ∃ (x : Fin Lx) (y : Fin Ly),
      zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))} := by
  classical
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hb
  have hem : e ∈ zSupportEdges v := by rw [heq]; simp
  have hez : isZ e = true := (mem_zSupportEdges.mp hem).2
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
  · simp [isZ, olEX] at hez
  · simp [isZ, olEY] at hez
  · have hi : i = (0 : Fin (2 - 1)) := by
      apply Fin.ext
      omega
    refine ⟨x, y, ?_⟩
    simpa [hi, olEZ] using heq

lemma starFaces_eq_faceSet {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) :
    starFaces Lx Ly x y =
      SlabFaceDegree.faceSet (Lx:=Lx) (Ly:=Ly) (Lz:=2)
        (olEZ x y (0 : Fin (2 - 1))) := by
  apply Finset.Subset.antisymm
  · intro f hf
    simp only [starFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact SlabFaceDegree.mem_faceSet.mpr (by
        simp [olFXZ, olFaceBoundary, olEZ])
    · exact SlabFaceDegree.mem_faceSet.mpr (by
        have := olEZ_mem_olFXZ_prev (Lx:=Lx) hx x y (0 : Fin (2 - 1))
        simpa [olFXZ, olFaceBoundary, olEZ] using this)
    · exact SlabFaceDegree.mem_faceSet.mpr (by
        simp [olFYZ, olFaceBoundary, olEZ])
    · exact SlabFaceDegree.mem_faceSet.mpr (by
        have := olEZ_mem_olFYZ_prev (Ly:=Ly) hy x y (0 : Fin (2 - 1))
        simpa [olFYZ, olFaceBoundary, olEZ] using this)
  · intro f hf
    rcases faceSet_EZ_subset_Lz2 hx hy x y (0 : Fin (2 - 1)) f hf with
      rfl | rfl | rfl | rfl <;> simp [starFaces]

lemma starFaces_card {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) :
    (starFaces Lx Ly x y).card = 4 := by
  rw [starFaces_eq_faceSet hx hy x y]
  exact faceSet_EZ_card_Lz2 (Lx:=Lx) (Ly:=Ly) hx hy x y (0 : Fin (2 - 1))


lemma qFaces_eq_starFaces_of_singleton {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2} {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))}) :
    qFaces v = starFaces Lx Ly x y := by
  classical
  ext f
  rw [starFaces_eq_faceSet hx hy x y]
  constructor
  · intro hf
    have hz1 : zFaceCount v f = 1 := qFaces_zFaceCount_one hf
    by_contra hfset
    have hbnot : olEZ x y (0 : Fin (2 - 1)) ∉ olFaceBoundary f :=
      fun hb => hfset (SlabFaceDegree.mem_faceSet.mpr hb)
    have hzero : zFaceCount v f = 0 := by
      rw [zFaceCount, hzs]
      have hempty : ({e ∈ ({olEZ x y (0 : Fin (2 - 1))} :
          Finset (OLEdge Lx Ly 2)) | f ∈ SlabFaceDegree.faceSet e}) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro e he hfe
        rw [Finset.mem_singleton] at he
        subst e
        exact hfset hfe
      rw [hempty]
      simp
    omega
  · intro hfset
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact faceSet_EZ_vertical hx hy x y (0 : Fin (2 - 1)) hfset
    · have hsingle : ({e ∈ ({olEZ x y (0 : Fin (2 - 1))} :
          Finset (OLEdge Lx Ly 2)) | f ∈ SlabFaceDegree.faceSet e}) =
          {olEZ x y (0 : Fin (2 - 1))} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩
          rfl
        · intro he
          rw [he]
          exact ⟨rfl, hfset⟩
      rw [zFaceCount, hzs, hsingle]
      simp

lemma qFaces_card_of_singleton {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2} {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))}) :
    (qFaces v).card = 4 := by
  rw [qFaces_eq_starFaces_of_singleton hx hy hzs, starFaces_card hx hy x y]


lemma horizontalSupport_subset_starFaces {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))}) :
    ∀ e ∈ horizontalSupportEdges v,
      ∃ f ∈ starFaces Lx Ly x y, e ∈ olFaceBoundary f := by
  classical
  let q := qFaces v
  have hqcard : q.card = 4 := by
    simpa [q] using qFaces_card_of_singleton (Lx:=Lx) (Ly:=Ly) hx hy hzs
  have hHcard : (horizontalSupportEdges v).card = 4 := by
    have hpart := weight_five_support_decomposition v hw
    rw [hzs] at hpart
    simp at hpart
    omega
  have hex : ∀ f : {f // f ∈ q},
      ∃ e, e ∈ horizontalSupportEdges v ∧
        f.1 ∈ SlabFaceDegree.faceSet e := by
    intro f
    exact exists_horizontal_of_qFace v hker f.2
  let e : {f // f ∈ q} → OLEdge Lx Ly 2 :=
    fun f => Classical.choose (hex f)
  have he_mem : ∀ f : {f // f ∈ q},
      e f ∈ horizontalSupportEdges v ∧
        f.1 ∈ SlabFaceDegree.faceSet (e f) :=
    fun f => Classical.choose_spec (hex f)
  have he_inj : Function.Injective e := by
    intro f g hfg
    apply Subtype.ext
    have hz : isZ (e f) = false :=
      (Finset.mem_filter.mp (he_mem f).1).2.2
    have hcard := horizontalVerticalFaceFilter_card
      (Lx:=Lx) (Ly:=Ly) hx hy (e:=e f) hz
    have hfmem : f.1 ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun a => a ∈ SlabFaceDegree.faceSet (e f)) := by
      refine Finset.mem_filter.mpr ⟨?_, (he_mem f).2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, qFaces_vertical f.2⟩
    have hgmem : g.1 ∈ (verticalFaces (Lx:=Lx) (Ly:=Ly)).filter
        (fun a => a ∈ SlabFaceDegree.faceSet (e f)) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, qFaces_vertical g.2⟩
      · simpa [hfg] using (he_mem g).2
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hfa : f.1 = a := by
      have := hfmem
      rw [ha] at this
      simpa using this
    have hga : g.1 = a := by
      have := hgmem
      rw [ha] at this
      simpa using this
    exact hfa.trans hga.symm
  let E : Finset (OLEdge Lx Ly 2) := q.attach.image e
  have hEcard : E.card = 4 := by
    change (q.attach.image e).card = 4
    rw [Finset.card_image_of_injective (s:=q.attach) (f:=e) he_inj]
    simp [hqcard]
  have hEsub : E ⊆ horizontalSupportEdges v := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨f, hf, rfl⟩
    exact (he_mem f).1
  have hEeq : E = horizontalSupportEdges v := by
    apply Finset.eq_of_subset_of_card_le hEsub
    rw [hEcard, hHcard]
  intro h hh
  have hE : h ∈ E := by rw [hEeq]; exact hh
  rcases Finset.mem_image.mp hE with ⟨f, hf, rfl⟩
  have hfstar : f.1 ∈ starFaces Lx Ly x y := by
    have hfq : f.1 ∈ qFaces v := f.2
    have := qFaces_eq_starFaces_of_singleton (Lx:=Lx) (Ly:=Ly) hx hy hzs
    rw [this] at hfq
    exact hfq
  exact ⟨f.1, hfstar,
    SlabFaceDegree.mem_faceSet.mp (he_mem f).2⟩


lemma horizontal_mem_starCandidates_of_starFace {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (_hx : 3 ≤ Lx) (_hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly)
    {f : OLFace Lx Ly 2} (hf : f ∈ starFaces Lx Ly x y)
    {e : OLEdge Lx Ly 2} (he : e ∈ olFaceBoundary f) (hz : isZ e = false) :
    e ∈ starCandidates Lx Ly x y := by
  simp only [starFaces, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [SlabFaceIntersection.mem_olFXZ_boundary] at he
    rcases he with h | h | h | h
    · subst e
      simp [starCandidates, starLayerCandidates, olZ]
    · subst e
      simp [isZ, olEZ] at hz
    · subst e
      simp [starCandidates, starLayerCandidates, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz
  · rw [SlabFaceIntersection.mem_olFXZ_boundary] at he
    rcases he with h | h | h | h
    · subst e
      simp [starCandidates, starLayerCandidates, olZ, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz
    · subst e
      simp [starCandidates, starLayerCandidates, olZ, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz
  · rw [SlabFaceIntersection.mem_olFYZ_boundary] at he
    rcases he with h | h | h | h
    · subst e
      simp [starCandidates, starLayerCandidates, olZ]
    · subst e
      simp [isZ, olEZ] at hz
    · subst e
      simp [starCandidates, starLayerCandidates, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz
  · rw [SlabFaceIntersection.mem_olFYZ_boundary] at he
    rcases he with h | h | h | h
    · subst e
      simp [starCandidates, starLayerCandidates, olZ, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz
    · subst e
      simp [starCandidates, starLayerCandidates, olZ, olZSucc]
    · subst e
      simp [isZ, olEZ] at hz

lemma horizontalSupport_subset_starCandidates {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))}) :
    horizontalSupportEdges v ⊆ starCandidates Lx Ly x y := by
  intro e he
  rcases horizontalSupport_subset_starFaces (Lx:=Lx) (Ly:=Ly)
    hx hy v hker hw hzs e he with ⟨f, hf, hb⟩
  have hz : isZ e = false := (Finset.mem_filter.mp he).2.2
  exact horizontal_mem_starCandidates_of_starFace hx hy x y hf hb hz


lemma mem_starCandidates_FXY {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) {e : OLEdge Lx Ly 2}
    (he : e ∈ starCandidates Lx Ly x y)
    (hb : e ∈ olFaceBoundary (olFXY x y z)) :
    e = olEX x y z ∨ e = olEY x y z := by
  rw [SlabFaceIntersection.mem_olFXY_boundary] at hb
  rcases hb with h | h | h | h
  · subst e; exact Or.inl rfl
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextX_ne hx x, olNextY_ne hy y, olPrevX_ne hx x,
      olPrevY_ne hy y] at he
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextX_ne hx x, olNextY_ne hy y, olPrevX_ne hx x,
      olPrevY_ne hy y] at he
  · subst e; exact Or.inr rfl


lemma even_mem_pair_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hab : a ≠ b)
    (hsub : S ⊆ ({a, b} : Finset α)) (heven : Even S.card) :
    a ∈ S ↔ b ∈ S := by
  constructor
  · intro ha
    by_contra hb
    have hsubA : S ⊆ ({a} : Finset α) := by
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | h
      · simp
      · rw [Finset.mem_singleton] at h
        exact False.elim (hb (h ▸ he))
    have hle : S.card ≤ 1 := by
      simpa using Finset.card_le_card hsubA
    have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
    rcases heven with ⟨k, hk⟩
    omega
  · intro hb
    by_contra ha
    have hsubB : S ⊆ ({b} : Finset α) := by
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | h
      · exact False.elim (ha (by simpa using he))
      · simpa using h
    have hle : S.card ≤ 1 := by
      simpa using Finset.card_le_card hsubB
    have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hb⟩
    rcases heven with ⟨k, hk⟩
    omega


lemma horizontalSupport_FXY_filter_subset {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2} {x : Fin Lx} {y : Fin Ly}
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    ((horizontalSupportEdges v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e)) ⊆
      ({olEX x y z, olEY x y z} : Finset (OLEdge Lx Ly 2)) := by
  intro e he
  have hH : e ∈ horizontalSupportEdges v := (Finset.mem_filter.mp he).1
  have hface : olFXY x y z ∈ SlabFaceDegree.faceSet e :=
    (Finset.mem_filter.mp he).2
  have hb : e ∈ olFaceBoundary (olFXY x y z) :=
    SlabFaceDegree.mem_faceSet.mp hface
  rcases mem_starCandidates_FXY hx hy x y z (Hsub hH) hb with rfl | rfl
  · simp
  · simp

lemma horizontalSupport_FXY_even {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (_hx : 3 ≤ Lx) (_hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))})
    (z : Fin 2) :
    Even (((horizontalSupportEdges v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e)).card) := by
  classical
  have hzempty : (zSupportEdges v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e) = ∅ := by
    rw [hzs]
    apply Finset.filter_eq_empty_iff.mpr
    intro e he hfe
    rw [Finset.mem_singleton] at he
    subst e
    have hb : olEZ x y (0 : Fin (2 - 1)) ∈ olFaceBoundary (olFXY x y z) :=
      SlabFaceDegree.mem_faceSet.mp hfe
    rw [SlabFaceIntersection.mem_olFXY_boundary] at hb
    simp [olEZ, olEX, olEY] at hb
  have hzempty' : ({e ∈ ({olEZ x y (0 : Fin (2 - 1))} :
      Finset (OLEdge Lx Ly 2)) | olFXY x y z ∈ SlabFaceDegree.faceSet e}) = ∅ := by
    simpa [hzs] using hzempty
  have hfilter : (edgeSupport v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e) =
      (horizontalSupportEdges v).filter
        (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e) := by
    rw [edgeSupport_eq_z_union_horizontal, Finset.filter_union, hzs,
      hzempty', Finset.empty_union]
  have hEven : Even (((edgeSupport v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e)).card) := by
    simpa [edgeSupport, SlabWeightFourGeneral.support] using
      SlabWeightFourGeneral.support_even (Lx:=Lx) (Ly:=Ly) v hker (olFXY x y z)
  rw [hfilter] at hEven
  exact hEven


lemma mem_starCandidates_FXY_prev {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) {e : OLEdge Lx Ly 2}
    (he : e ∈ starCandidates Lx Ly x y)
    (hb : e ∈ olFaceBoundary (olFXY (olPrevX (Lx:=Lx) x) y z)) :
    e = olEX (olPrevX (Lx:=Lx) x) y z ∨ e = olEY x y z := by
  rw [SlabFaceIntersection.mem_olFXY_boundary] at hb
  rcases hb with h | h | h | h
  · subst e; exact Or.inl rfl
  · subst e
    right
    simp [olNextX_prevX hx x]
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextX_prevX hx x, olNextY_ne hy y, olPrevX_ne hx x,
      olPrevY_ne hy y] at he
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextX_prevX hx x, olNextY_ne hy y, olPrevX_ne hx x,
      olPrevY_ne hy y] at he

lemma mem_starCandidates_FXY_prevY {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) {e : OLEdge Lx Ly 2}
    (he : e ∈ starCandidates Lx Ly x y)
    (hb : e ∈ olFaceBoundary (olFXY x (olPrevY (Ly:=Ly) y) z)) :
    e = olEX x y z ∨ e = olEY x (olPrevY (Ly:=Ly) y) z := by
  rw [SlabFaceIntersection.mem_olFXY_boundary] at hb
  rcases hb with h | h | h | h
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextY_prevY hy y, olNextX_ne hx x, olPrevX_ne hx x,
      olPrevY_ne hy y] at he
  · subst e
    simp [starCandidates, starLayerCandidates, olEX, olEY,
      olNextY_prevY hy y, olNextX_ne hx x, olPrevX_ne hx x,
      olPrevY_ne hy y] at he
  · subst e
    left
    simp [olNextY_prevY hy y]
  · subst e; exact Or.inr rfl


lemma horizontalSupport_FXY_prev_filter_subset {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2} {x : Fin Lx} {y : Fin Ly}
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    ((horizontalSupportEdges v).filter
      (fun e => olFXY (olPrevX (Lx:=Lx) x) y z ∈
        SlabFaceDegree.faceSet e)) ⊆
      ({olEX (olPrevX (Lx:=Lx) x) y z, olEY x y z} :
        Finset (OLEdge Lx Ly 2)) := by
  intro e he
  have hH : e ∈ horizontalSupportEdges v := (Finset.mem_filter.mp he).1
  have hface : olFXY (olPrevX (Lx:=Lx) x) y z ∈
      SlabFaceDegree.faceSet e := (Finset.mem_filter.mp he).2
  have hb : e ∈ olFaceBoundary (olFXY (olPrevX (Lx:=Lx) x) y z) :=
    SlabFaceDegree.mem_faceSet.mp hface
  rcases mem_starCandidates_FXY_prev hx hy x y z (Hsub hH) hb with rfl | rfl
  · simp
  · simp

lemma horizontalSupport_FXY_prevY_filter_subset {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2} {x : Fin Lx} {y : Fin Ly}
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    ((horizontalSupportEdges v).filter
      (fun e => olFXY x (olPrevY (Ly:=Ly) y) z ∈
        SlabFaceDegree.faceSet e)) ⊆
      ({olEX x y z, olEY x (olPrevY (Ly:=Ly) y) z} :
        Finset (OLEdge Lx Ly 2)) := by
  intro e he
  have hH : e ∈ horizontalSupportEdges v := (Finset.mem_filter.mp he).1
  have hface : olFXY x (olPrevY (Ly:=Ly) y) z ∈
      SlabFaceDegree.faceSet e := (Finset.mem_filter.mp he).2
  have hb : e ∈ olFaceBoundary (olFXY x (olPrevY (Ly:=Ly) y) z) :=
    SlabFaceDegree.mem_faceSet.mp hface
  rcases mem_starCandidates_FXY_prevY hx hy x y z (Hsub hH) hb with rfl | rfl
  · simp
  · simp

lemma starLayer_A_C_iff {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))})
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    olEX x y z ∈ horizontalSupportEdges v ↔
      olEY x y z ∈ horizontalSupportEdges v := by
  have hsub := horizontalSupport_FXY_filter_subset hx hy Hsub z
  have hEven := horizontalSupport_FXY_even hx hy v hker hzs z
  have hne : olEX x y z ≠ olEY x y z := by simp [olEX, olEY]
  have h := even_mem_pair_iff hne hsub hEven
  have hEX : olFXY x y z ∈ SlabFaceDegree.faceSet (olEX x y z) :=
    SlabFaceDegree.mem_faceSet.mpr (by simp [olFXY, olFaceBoundary, olEX])
  have hEY : olFXY x y z ∈ SlabFaceDegree.faceSet (olEY x y z) :=
    SlabFaceDegree.mem_faceSet.mpr (by simp [olFXY, olFaceBoundary, olEY])
  simpa [Finset.mem_filter, hEX, hEY] using h


lemma horizontalSupport_FXY_even_general {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {e0 : OLEdge Lx Ly 2}
    (hzs : zSupportEdges v = {e0})
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    Even (((horizontalSupportEdges v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e)).card) := by
  classical
  have hez : isZ e0 = true := by
    have hem : e0 ∈ zSupportEdges v := by rw [hzs]; simp
    exact (mem_zSupportEdges.mp hem).2
  have hzempty : ({e ∈ ({e0} : Finset (OLEdge Lx Ly 2)) |
      olFXY x y z ∈ SlabFaceDegree.faceSet e}) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he hfe
    rw [Finset.mem_singleton] at he
    subst e
    rcases e0 with e1 | e2 | e3
    · simp [isZ, olEX] at hez
    · simp [isZ, olEY] at hez
    · rcases e3 with ⟨x0, y0, i0⟩
      have hb : olEZ x0 y0 i0 ∈ olFaceBoundary (olFXY x y z) :=
        SlabFaceDegree.mem_faceSet.mp hfe
      rw [SlabFaceIntersection.mem_olFXY_boundary] at hb
      simp [olEZ, olEX, olEY] at hb
  have hfilter : (edgeSupport v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e) =
      (horizontalSupportEdges v).filter
        (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e) := by
    rw [edgeSupport_eq_z_union_horizontal, Finset.filter_union, hzs,
      hzempty, Finset.empty_union]
  have hEven : Even (((edgeSupport v).filter
      (fun e => olFXY x y z ∈ SlabFaceDegree.faceSet e)).card) := by
    simpa [edgeSupport, SlabWeightFourGeneral.support] using
      SlabWeightFourGeneral.support_even (Lx:=Lx) (Ly:=Ly) v hker (olFXY x y z)
  rw [hfilter] at hEven
  exact hEven


lemma starLayer_B_C_iff {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))})
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    olEX (olPrevX (Lx:=Lx) x) y z ∈ horizontalSupportEdges v ↔
      olEY x y z ∈ horizontalSupportEdges v := by
  have hsub := horizontalSupport_FXY_prev_filter_subset hx hy Hsub z
  have hEven := horizontalSupport_FXY_even_general v hker hzs
    (olPrevX (Lx:=Lx) x) y z
  have hne : olEX (olPrevX (Lx:=Lx) x) y z ≠ olEY x y z := by
    simp [olEX, olEY]
  have h := even_mem_pair_iff hne hsub hEven
  have hEX : olFXY (olPrevX (Lx:=Lx) x) y z ∈
      SlabFaceDegree.faceSet (olEX (olPrevX (Lx:=Lx) x) y z) :=
    SlabFaceDegree.mem_faceSet.mpr (by simp [olFXY, olFaceBoundary, olEX])
  have hEY : olFXY (olPrevX (Lx:=Lx) x) y z ∈
      SlabFaceDegree.faceSet (olEY x y z) :=
    SlabFaceDegree.mem_faceSet.mpr (by
      simp [olFXY, olFaceBoundary, olEY, olNextX_prevX hx x])
  simpa [Finset.mem_filter, hEX, hEY] using h

lemma starLayer_A_D_iff {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))})
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y)
    (z : Fin 2) :
    olEX x y z ∈ horizontalSupportEdges v ↔
      olEY x (olPrevY (Ly:=Ly) y) z ∈ horizontalSupportEdges v := by
  have hsub := horizontalSupport_FXY_prevY_filter_subset hx hy Hsub z
  have hEven := horizontalSupport_FXY_even_general v hker hzs x
    (olPrevY (Ly:=Ly) y) z
  have hne : olEX x y z ≠ olEY x (olPrevY (Ly:=Ly) y) z := by
    simp [olEX, olEY]
  have h := even_mem_pair_iff hne hsub hEven
  have hEX : olFXY x (olPrevY (Ly:=Ly) y) z ∈
      SlabFaceDegree.faceSet (olEX x y z) :=
    SlabFaceDegree.mem_faceSet.mpr (by
      simp [olFXY, olFaceBoundary, olEX, olNextY_prevY hy y])
  have hEY : olFXY x (olPrevY (Ly:=Ly) y) z ∈
      SlabFaceDegree.faceSet (olEY x (olPrevY (Ly:=Ly) y) z) :=
    SlabFaceDegree.mem_faceSet.mpr (by
      simp [olFXY, olFaceBoundary, olEY])
  simpa [Finset.mem_filter, hEX, hEY] using h


lemma starLayerCandidates_card {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    (starLayerCandidates Lx Ly x y z).card = 4 := by
  have hAB : olEX x y z ≠ olEX (olPrevX (Lx:=Lx) x) y z := by
    intro h
    have hx' := (SlabFaceIntersection.olEX_inj.mp h).1
    exact (olPrevX_ne hx x) hx'.symm
  have hAC : olEX x y z ≠ olEY x y z := by simp [olEX, olEY]
  have hAD : olEX x y z ≠ olEY x (olPrevY (Ly:=Ly) y) z := by
    simp [olEX, olEY]
  have hBC : olEX (olPrevX (Lx:=Lx) x) y z ≠ olEY x y z := by
    simp [olEX, olEY]
  have hBD : olEX (olPrevX (Lx:=Lx) x) y z ≠
      olEY x (olPrevY (Ly:=Ly) y) z := by
    simp [olEX, olEY]
  have hCD : olEY x y z ≠ olEY x (olPrevY (Ly:=Ly) y) z := by
    intro h
    have hy' := (SlabFaceIntersection.olEY_inj.mp h).2.1
    exact (olPrevY_ne hy y) hy'.symm
  simp [starLayerCandidates, hAB, hAC, hAD, hBC, hBD, hCD]


lemma horizontalSupport_eq_starLayer {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (v : OLEdge Lx Ly 2 → ZMod 2)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    {x : Fin Lx} {y : Fin Ly}
    (hzs : zSupportEdges v = {olEZ x y (0 : Fin (2 - 1))})
    (Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y) :
    horizontalSupportEdges v = starLayerCandidates Lx Ly x y 0 ∨
      horizontalSupportEdges v = starLayerCandidates Lx Ly x y 1 := by
  classical
  have hHcard : (horizontalSupportEdges v).card = 4 := by
    have hpart := weight_five_support_decomposition v hw
    rw [hzs] at hpart
    simp at hpart
    omega
  have hHsub : horizontalSupportEdges v ⊆
      starLayerCandidates Lx Ly x y 0 ∪ starLayerCandidates Lx Ly x y 1 := by
    simpa [starCandidates] using Hsub
  have hL0card : (starLayerCandidates Lx Ly x y 0).card = 4 :=
    starLayerCandidates_card hx hy x y 0
  have hL1card : (starLayerCandidates Lx Ly x y 1).card = 4 :=
    starLayerCandidates_card hx hy x y 1
  by_cases hA0 : olEX x y (0 : Fin 2) ∈ horizontalSupportEdges v
  · left
    have hC0 : olEY x y (0 : Fin 2) ∈ horizontalSupportEdges v :=
      (starLayer_A_C_iff hx hy v hker hzs Hsub 0).mp hA0
    have hB0 : olEX (olPrevX (Lx:=Lx) x) y (0 : Fin 2) ∈
        horizontalSupportEdges v :=
      (starLayer_B_C_iff hx hy v hker hzs Hsub 0).mpr hC0
    have hD0 : olEY x (olPrevY (Ly:=Ly) y) (0 : Fin 2) ∈
        horizontalSupportEdges v :=
      (starLayer_A_D_iff hx hy v hker hzs Hsub 0).mp hA0
    have hL0sub : starLayerCandidates Lx Ly x y 0 ⊆ horizontalSupportEdges v := by
      intro e he
      simp only [starLayerCandidates, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hA0
      · exact hB0
      · exact hC0
      · exact hD0
    exact (Finset.eq_of_subset_of_card_le hL0sub
      (by rw [hHcard, hL0card])).symm
  · right
    have hC0not : olEY x y (0 : Fin 2) ∉ horizontalSupportEdges v := by
      intro hC0
      exact hA0 ((starLayer_A_C_iff hx hy v hker hzs Hsub 0).mpr hC0)
    have hB0not : olEX (olPrevX (Lx:=Lx) x) y (0 : Fin 2) ∉
        horizontalSupportEdges v := by
      intro hB0
      exact hC0not ((starLayer_B_C_iff hx hy v hker hzs Hsub 0).mp hB0)
    have hD0not : olEY x (olPrevY (Ly:=Ly) y) (0 : Fin 2) ∉
        horizontalSupportEdges v := by
      intro hD0
      exact hA0 ((starLayer_A_D_iff hx hy v hker hzs Hsub 0).mpr hD0)
    have hHsubL1 : horizontalSupportEdges v ⊆
        starLayerCandidates Lx Ly x y 1 := by
      intro e he
      rcases Finset.mem_union.mp (hHsub he) with hL0 | hL1
      · simp only [starLayerCandidates, Finset.mem_insert, Finset.mem_singleton] at hL0
        rcases hL0 with rfl | rfl | rfl | rfl
        · exact False.elim (hA0 he)
        · exact False.elim (hB0not he)
        · exact False.elim (hC0not he)
        · exact False.elim (hD0not he)
      · exact hL1
    exact Finset.eq_of_subset_of_card_le hHsubL1 (by rw [hHcard, hL1card])


lemma no_weight_five_b_one_star_LxLy2 {Lx Ly : Nat}
    [NeZero Lx] [NeZero Ly] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5)
    (hb : (zSupportEdges v).card = 1) :
    ∃ (x : Fin Lx) (y : Fin Ly) (z0 : Fin 2),
      edgeSupport v = vertexStarSet Lx Ly x y z0 := by
  classical
  rcases unique_zSupport_edge (Lx:=Lx) (Ly:=Ly) hb with ⟨x, y, hzs⟩
  have Hsub : horizontalSupportEdges v ⊆ starCandidates Lx Ly x y :=
    horizontalSupport_subset_starCandidates (Lx:=Lx) (Ly:=Ly)
      hx hy v hker hw hzs
  rcases horizontalSupport_eq_starLayer (Lx:=Lx) (Ly:=Ly)
    hx hy v hker hw hzs Hsub with hH | hH
  · refine ⟨x, y, 0, ?_⟩
    rw [edgeSupport_eq_z_union_horizontal, hzs, hH]
    ext e
    simp [vertexStarSet, starLayerCandidates, olEZ, or_comm, or_assoc, or_left_comm]
  · refine ⟨x, y, 1, ?_⟩
    rw [edgeSupport_eq_z_union_horizontal, hzs, hH]
    ext e
    simp [vertexStarSet, starLayerCandidates, olEZ, or_comm, or_assoc, or_left_comm]


lemma eq_nextX_iff_eq_prevX {Lx : Nat} [NeZero Lx] (hx : 3 ≤ Lx) (a x : Fin Lx) :
    x = olNextX a ↔ a = olPrevX (Lx:=Lx) x := by
  constructor
  · intro h
    have hp := congrArg (olPrevX (Lx:=Lx)) h
    simpa [olPrevX_nextX hx a] using hp.symm
  · intro h
    have hn := congrArg (olNextX (Lx:=Lx)) h
    simpa [olNextX_prevX hx x] using hn.symm

lemma eq_nextY_iff_eq_prevY {Ly : Nat} [NeZero Ly] (hy : 3 ≤ Ly) (b y : Fin Ly) :
    y = olNextY b ↔ b = olPrevY (Ly:=Ly) y := by
  constructor
  · intro h
    have hp := congrArg (olPrevY (Ly:=Ly)) h
    simpa [olPrevY_nextY hy b] using hp.symm
  · intro h
    have hn := congrArg (olNextY (Ly:=Ly)) h
    simpa [olNextY_prevY hy y] using hn.symm

lemma vertexStarVertex_mem_support {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) (e : OLEdge Lx Ly 2) :
    (x, y, z) ∈ olEdgeSupport e ↔
      e ∈ vertexStarSet Lx Ly x y z := by
  rcases e with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, i⟩
  · simp only [vertexStarSet, olEdgeSupport, olEX, olEY, olEZ,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [eq_nextX_iff_eq_prevX hx a x]
    simp [eq_comm, and_assoc, and_left_comm, and_comm]
  · simp only [vertexStarSet, olEdgeSupport, olEX, olEY, olEZ,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [eq_nextY_iff_eq_prevY hy b y]
    simp [eq_comm, and_assoc, and_left_comm, and_comm]
  · simp only [vertexStarSet, olEdgeSupport, olEX, olEY, olEZ,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, olZ, olZSucc]
    have hi : i = (0 : Fin (2 - 1)) := by
      apply Fin.ext
      omega
    subst i
    have hz : z = 0 ∨ z = 1 := by
      fin_cases z <;> simp
    rcases hz with rfl | rfl <;>
      simp [eq_comm, and_assoc, and_left_comm, and_comm]




lemma vertexStarVec_apply_ne_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) (e : OLEdge Lx Ly 2) :
    vertexStarVec Lx Ly x y z e ≠ 0 ↔ (x, y, z) ∈ olEdgeSupport e := by
  simp [vertexStarVec, olHx]

lemma vertexStarVec_support_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    edgeSupport (vertexStarVec Lx Ly x y z) =
      vertexStarSet Lx Ly x y z := by
  ext e
  simp only [edgeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [vertexStarVec_apply_ne_zero]
  exact vertexStarVertex_mem_support hx hy x y z e
lemma vertexStarVec_zero_one {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    ∀ e, vertexStarVec Lx Ly x y z e = 0 ∨
      vertexStarVec Lx Ly x y z e = 1 := by
  intro e
  by_cases h : (x, y, z) ∈ olEdgeSupport e <;>
    simp [vertexStarVec, olHx, h]

lemma eq_of_edgeSupport_eq_zero_one {Lx Ly : Nat}
    {f g : OLEdge Lx Ly 2 → ZMod 2}
    (hs : edgeSupport f = edgeSupport g)
    (hf : ∀ e, f e = 0 ∨ f e = 1)
    (hg : ∀ e, g e = 0 ∨ g e = 1) : f = g := by
  funext e
  by_cases he : e ∈ edgeSupport f
  · have hfne : f e ≠ 0 := (Finset.mem_filter.mp he).2
    have hge : e ∈ edgeSupport g := by rw [← hs]; exact he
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
      have hge : e ∈ edgeSupport g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact he (by rw [hs]; exact hge)
    rw [hf0, hg0]


/-- General `Lx x Ly x 2` logical X distance is at least six for
`Lx, Ly >= 3`. -/
theorem slab_LxLy2_dX_ge_six {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ)) :
    6 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v := by
  by_contra hlt
  have hle5 : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v ≤ 5 := by omega
  have hge3 : 3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v :=
    olXLogical_weight_ge_three
      (Lx:=Lx) (Ly:=Ly) (Lz:=2) hx hy (by decide) v hker hne
  have hw5 : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 5 := by
    by_cases h4 : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 4
    · exact False.elim ((SlabWeightFourGeneral.no_weight_four_ker
        (Lx:=Lx) (Ly:=Ly) hx hy v hker) h4)
    · by_cases h3 : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 3
      · have hv0 := SlabXDistantFour.olXLogical_weight_ne_three
          (Lx:=Lx) (Ly:=Ly) (Lz:=2) hx hy (by decide) hker h3
        exact False.elim (hne hv0)
      · omega
  rcases weight_five_zSupport_cases_LxLy2 (Lx:=Lx) (Ly:=Ly)
    hx hy hker hw5 with h1 | h3 | h5
  · obtain ⟨x, y, z0, hstar⟩ :=
      no_weight_five_b_one_star_LxLy2 (Lx:=Lx) (Ly:=Ly)
        hx hy hker hw5 h1
    have hveq : v = vertexStarVec Lx Ly x y z0 := by
      apply eq_of_edgeSupport_eq_zero_one
      · rw [hstar, vertexStarVec_support_eq (Lx:=Lx) (Ly:=Ly) hx hy]
      · exact fun e => ol_zmod_eq_zero_or_one (v e)
      · exact vertexStarVec_zero_one x y z0
    have hmem := vertexStar_mem_hx_rowspace_LxLy2
      (Lx:=Lx) (Ly:=Ly) hx hy x y z0
    exact hnot (by simpa [hveq] using hmem)
  · exact False.elim (no_weight_five_b_three_LxLy2 (Lx:=Lx) (Ly:=Ly)
      hx hy hker hw5 h3)
  · have hh0 : (horizontalSupportEdges v).card = 0 := by
      have hpart := weight_five_support_decomposition (Lx:=Lx) (Ly:=Ly) v hw5
      omega
    exact False.elim (no_weight_five_zOnly_LxLy2 (Lx:=Lx) (Ly:=Ly)
      hx hy hker hw5 hh0)


/-- Auxiliary predicate for the `Lx x Ly x 2` distance bound.  The proved
theorem below includes the necessary nonzero hypothesis `v ≠ 0`. -/
def Lz2DxGeSix : Prop :=
  ∀ (Lx Ly : Nat) [NeZero Lx] [NeZero Ly],
    3 ≤ Lx → 3 ≤ Ly →
      ∀ v : OLEdge Lx Ly 2 → ZMod 2,
        (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0 →
        v ∉ LinearMap.range (Matrix.mulVecLin
          (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ) →
        6 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v

/-- Unproved target (a): the square `3 x 3 x Lz` family has logical X
distance at least six. -/
def Square3LzDxGeSix : Prop :=
  ∀ (Lz : Nat) [NeZero Lz], 2 ≤ Lz →
    ∀ v : OLEdge 3 3 Lz → ZMod 2,
      (olHz (Lx:=3) (Ly:=3) (Lz:=Lz)).mulVec v = 0 →
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHx (Lx:=3) (Ly:=3) (Lz:=Lz))ᵀ) →
      6 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v

end C1Generalization
end QecReproduction
