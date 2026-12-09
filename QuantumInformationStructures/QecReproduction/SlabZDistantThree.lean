module

/-
# Exact Z-side distance on the square `3 × 3` slab

This file packages the Z-type logical vectors of the open-boundary slab as
`IsZLogical`: vectors in `ker(Hx)` that are not in the row space of `Hz`.
It proves:

* `zlogical_weight_ge_three`: every nonzero logical Z has weight at least 3
  for `Lx,Ly ≥ 3`;
* `dZ_upper_three_three`: on `Lx = Ly = 3`, the explicit periodic loop
  `olZLoopVec` is a logical Z of weight 3 for every `Lz ≥ 2`;
* `slab_3_3_dZ_eq_three`: the lower and upper bounds combine to exact Z-side
  distance 3 on the square `3 × 3` slab;
* `dZ_le_min`: the same loop gives the general upper bound
  `dZ ≤ min Lx Ly`.

The general lower bound `dZ ≥ min Lx Ly` is **not** proved.  This is a
stabilizer/Pauli-weight statement, not a decoder, circuit-level, or
decoding-threshold result.  The `NeZero` instance assumptions are the ones
required by the slab construction; `2 ≤ Lz` supplies the `Lz` assumption in
the main theorem.
-/

public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace SlabZDistantThree

open Matrix

/-- A Z-type logical vector: it is in `ker(Hx)` and not in the row space of
`Hz`.  The `NeZero Lz` condition matches the cyclic loop construction and is
discharged by `2 ≤ Lz` in the main theorems. -/
def IsZLogical {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [_neZeroLz : NeZero Lz]
    (v : OLEdge Lx Ly Lz → ZMod 2) : Prop :=
  (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 ∧
  v ∉ LinearMap.range (Matrix.mulVecLin
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ)

/-- The Z-side lower bound for a general slab: every nonzero logical Z has
weight at least three. -/
theorem zlogical_weight_ge_three {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    (v : OLEdge Lx Ly Lz → ZMod 2)
    (hv : IsZLogical (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v) :
    3 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v := by
  have hLz0 : Lz ≠ 0 := by
    have h := hLz
    omega
  haveI : NeZero Lz := ⟨hLz0⟩
  refine olZLogical_weight_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy
    v hv.1 ?_
  intro h0
  apply hv.2
  rw [h0]
  exact ⟨0, by simp⟩

/-- The explicit Z loop gives a weight-three Z logical on the square
`3 × 3` slab, for every `Lz ≥ 2`. -/
theorem dZ_upper_three_three {Lz : Nat} [NeZero Lz] (hLz : 2 ≤ Lz) :
    ∃ v : OLEdge 3 3 Lz → ZMod 2,
      IsZLogical (Lx:=3) (Ly:=3) (Lz:=Lz) v ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v = 3 := by
  haveI : NeZero Lz := ⟨by omega⟩
  refine ⟨olZLoopVec (Lx:=3) (Ly:=3) (Lz:=Lz), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact olZLoop_kernel (Lx:=3) (Ly:=3) (Lz:=Lz) (by decide) (by decide)
    · exact olZLoop_not_stabilizer (Lx:=3) (Ly:=3) (Lz:=Lz)
        (by decide) (by decide)
  · simpa using olZLoop_weight (Lx:=3) (Ly:=3) (Lz:=Lz)

/-- Exact Z-side distance on the `3 × 3` slab with `Lz ≥ 2`: the lower bound
is three and a weight-three logical Z exists. -/
theorem slab_3_3_dZ_eq_three {Lz : Nat} [NeZero Lz] (hLz : 2 ≤ Lz) :
    (∀ v : OLEdge 3 3 Lz → ZMod 2,
      IsZLogical (Lx:=3) (Ly:=3) (Lz:=Lz) v →
      3 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v) ∧
    (∃ v : OLEdge 3 3 Lz → ZMod 2,
      IsZLogical (Lx:=3) (Ly:=3) (Lz:=Lz) v ∧
      olBitWeight (Lx:=3) (Ly:=3) (Lz:=Lz) v = 3) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact zlogical_weight_ge_three (Lx:=3) (Ly:=3) (Lz:=Lz)
      (by decide) (by decide) hLz v hv
  · exact dZ_upper_three_three (Lz:=Lz) hLz

/-- The same explicit loop gives the general upper bound
`dZ ≤ min Lx Ly`.  The matching lower bound is not asserted here. -/
theorem dZ_le_min {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ v : OLEdge Lx Ly Lz → ZMod 2,
      IsZLogical (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = min Lx Ly := by
  haveI : NeZero Lz := ⟨by omega⟩
  refine ⟨olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact olZLoop_kernel (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy
    · exact olZLoop_not_stabilizer (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy
  · exact olZLoop_weight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)

end SlabZDistantThree
end QecReproduction
