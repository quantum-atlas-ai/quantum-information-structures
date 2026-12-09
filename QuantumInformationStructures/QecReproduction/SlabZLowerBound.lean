module

/-
# Partial route to the general Z-distance lower bound

This file records the horizontal-projection layer of the attempted
`dZ >= min(Lx,Ly)` proof.  For a slab edge vector `v`, `zHorizProj v` sums the
`EX`/`EY` coefficients over all z layers and ignores `EZ`.  It proves:

* the projection is linear at the level of the explicit formulas;
* its support is contained in the image of the support of `v`, hence
  `rWeight (zHorizProj v) <= olBitWeight v`;
* if the projected 1-chain is a two-dimensional cocycle with a nonzero
  cohomology class, the rectangular-torus lower bound gives
  `min Lx Ly <= olBitWeight v`.

The missing step is proving that the projection of a logical Z cycle (in
`ker(olHx)` and not in `range((olHz)ᵀ)`) is always a nonzero two-dimensional
class.  The projection of a cycle is not automatically a two-dimensional
cocycle: vertical `EZ` edges disappear and horizontal edges from adjacent
layers can cancel.  A complete proof would need to construct a face potential
for `Hzᵀ` when all horizontal windings vanish, instead of merely projecting.
-/

public import QuantumInformationStructures.QecReproduction.SlabLayerProjection

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace SlabZLowerBound

open Matrix

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- The horizontal projection: sum the `EX`/`EY` coefficients over all layers
and ignore `EZ` edges. -/
def zHorizProj (v : OLEdge Lx Ly Lz → ZMod 2) : REdge Lx Ly → ZMod 2
  | (x, y, false) => ∑ z : Fin Lz, v (olEY x y z)
  | (x, y, true) => ∑ z : Fin Lz, v (olEX x y z)

/-- The horizontal edge at layer `z` corresponding to a projected rectangle
edge. -/
def zHorizREdge (z : Fin Lz) : REdge Lx Ly → OLEdge Lx Ly Lz
  | (x, y, false) => olEY x y z
  | (x, y, true) => olEX x y z

/-- Projection back to the rectangle; `EZ` edges map to a harmless default. -/
def rEdgeOfOLEdge : OLEdge Lx Ly Lz → REdge Lx Ly
  | Sum.inl (x, y, _) => rV x y
  | Sum.inr (Sum.inl (x, y, _)) => rH x y
  | Sum.inr (Sum.inr (_, _, _)) => rH (0 : Fin Lx) (0 : Fin Ly)

omit [NeZero Lx] [NeZero Ly] in
lemma zHorizProj_apply (v : OLEdge Lx Ly Lz → ZMod 2) (q : REdge Lx Ly) :
    zHorizProj v q = ∑ z : Fin Lz, v (zHorizREdge (Lx:=Lx) (Ly:=Ly) z q) := by
  rcases q with ⟨x, y, b⟩
  cases b <;> rfl

lemma rEdgeOfOLEdge_zHorizREdge (z : Fin Lz) (q : REdge Lx Ly) :
    rEdgeOfOLEdge (Lx:=Lx) (Ly:=Ly) (zHorizREdge (Lx:=Lx) (Ly:=Ly) z q) = q := by
  rcases q with ⟨x, y, b⟩
  cases b <;> rfl

lemma zHorizProj_support_subset (v : OLEdge Lx Ly Lz → ZMod 2) :
    rSupport (zHorizProj v) ⊆
      (olBitSupport (Lx:=Lx) (Ly:=Ly) v).image
        (rEdgeOfOLEdge (Lx:=Lx) (Ly:=Ly)) := by
  intro q hq
  have hqsum : (∑ z : Fin Lz, v (zHorizREdge (Lx:=Lx) (Ly:=Ly) z q)) ≠ 0 := by
    simpa [zHorizProj_apply] using (Finset.mem_filter.mp hq).2
  have hex : ∃ z : Fin Lz, v (zHorizREdge (Lx:=Lx) (Ly:=Ly) z q) ≠ 0 := by
    by_contra h
    apply hqsum
    apply Finset.sum_eq_zero
    intro z _
    by_contra hz
    exact h ⟨z, hz⟩
  rcases hex with ⟨z, hz⟩
  refine Finset.mem_image.mpr ⟨zHorizREdge (Lx:=Lx) (Ly:=Ly) z q, ?_, ?_⟩
  · simp [olBitSupport, hz]
  · exact rEdgeOfOLEdge_zHorizREdge z q

lemma zHorizProj_weight_le (v : OLEdge Lx Ly Lz → ZMod 2) :
    rWeight (zHorizProj v) ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) v := by
  have hsub := zHorizProj_support_subset v
  have hcard : (rSupport (zHorizProj v)).card ≤
      ((olBitSupport (Lx:=Lx) (Ly:=Ly) v).image
        (rEdgeOfOLEdge (Lx:=Lx) (Ly:=Ly))).card :=
    Finset.card_le_card hsub
  exact hcard.trans (Finset.card_image_le.trans_eq rfl)

/-- Conditional lower bound: if the horizontal projection is a two-dimensional
cocycle with a nonzero class, the rectangular-torus theorem gives the desired
Z-side weight bound. -/
lemma zHorizProj_weight_ge_min_of_nonzero_class
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly Lz → ZMod 2}
    (hcoch : IsCocycle (zHorizProj v))
    (hnonzero : NonzeroCohomologyClass (zHorizProj v)) :
    min Lx Ly ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) v := by
  exact (torus_cocycle_weight_ge_min hx hy hcoch hnonzero).trans
    (zHorizProj_weight_le v)

end SlabZLowerBound
end QecReproduction
