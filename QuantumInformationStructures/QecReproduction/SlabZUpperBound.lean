module

/-
# Explicit Z-type logical loop of weight `min(Lx,Ly)`

This file packages the existing minimal Z loop from
`Open3DSlabXConstruction.lean` as `zCycleVec` and records the four facts needed
for the Z-distance upper bound:

* its weight is `min Lx Ly`;
* it lies in `ker(olHx)`;
* it is not in the row space of `olHz`;
* consequently there is a nonzero Z logical vector of weight `min Lx Ly`.

If `Lx ≤ Ly`, `olZLoop` is an x-cycle at fixed `y = 0, z = 0`; otherwise it is
a y-cycle at fixed `x = 0, z = 0`.  This is an upper bound only: the matching
lower bound `dZ ≥ min(Lx,Ly)` is not proved here.
-/

public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace SlabZUpperBound

open Matrix

/-- The explicit single-layer Z cycle: an x-cycle when `Lx ≤ Ly`, otherwise a
y-cycle, at the first layer and first transverse coordinate. -/
def zCycleVec {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    OLEdge Lx Ly Lz → ZMod 2 :=
  olZLoopVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)

lemma zCycleVec_weight {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (zCycleVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) =
      min Lx Ly := by
  simpa [zCycleVec] using olZLoop_weight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)

lemma zCycleVec_kernel {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (zCycleVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)) = 0 := by
  simpa [zCycleVec] using
    olZLoop_kernel (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy

lemma zCycleVec_not_mem_range {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    zCycleVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) ∉
      LinearMap.range (Matrix.mulVecLin
        (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) := by
  simpa [zCycleVec] using
    olZLoop_not_stabilizer (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy

/-- A nonzero Z logical vector of weight `min(Lx,Ly)` gives the upper bound
`dZ ≤ min(Lx,Ly)` on the open-boundary slab. -/
theorem slab_dZ_le_min {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (_hLz : 2 ≤ Lz) :
    ∃ v : OLEdge Lx Ly Lz → ZMod 2,
      (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 ∧
      v ≠ 0 ∧
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = min Lx Ly := by
  refine ⟨zCycleVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz),
    zCycleVec_kernel hLx hLy, ?_, zCycleVec_not_mem_range hLx hLy,
    zCycleVec_weight⟩
  intro hv
  have hw := zCycleVec_weight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
  rw [hv, olBitWeight] at hw
  simp at hw
  have hmin : 0 < min Lx Ly :=
    Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_min.mpr ⟨hLx, hLy⟩)
  omega

end SlabZUpperBound
end QecReproduction
