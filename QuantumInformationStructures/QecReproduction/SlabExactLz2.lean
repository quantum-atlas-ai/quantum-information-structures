module

public import QuantumInformationStructures.QecReproduction.SlabLayerProjection
public import QuantumInformationStructures.QecReproduction.SlabUpperBound

/-!
# Exact `Lz = 2` slab X-distance

This file packages the matching lower and upper bounds for the open-boundary
`Lx x Ly x 2` slab.  It does not claim the general-`Lz` formula.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace QecReproduction

open Matrix

/-- For `Lz = 2`, the X distance is exactly `2 * min Lx Ly`:
every nonzero logical X vector has weight at least that value, and an explicit
logical X vector attains it. -/
theorem slab_LxLy2_dX_eq_two_min {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) :
    (∀ v : OLEdge Lx Ly 2 → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0 →
      v ≠ 0 →
      v ∉ LinearMap.range
        (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ) →
      2 * min Lx Ly ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v) ∧
    (∃ v : OLEdge Lx Ly 2 → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0 ∧
      v ≠ 0 ∧
      v ∉ LinearMap.range
        (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ) ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = 2 * min Lx Ly) := by
  constructor
  · intro v hker hne hnot
    exact slab_LxLy2_dX_ge_two_min hx hy hker hne hnot
  · rcases SlabUpperBound.slab_dX_le_min_mul_Lz Lx Ly 2 hx hy (by decide) with
      ⟨v, hker, hne, hnot, hw⟩
    refine ⟨v, hker, hne, hnot, ?_⟩
    calc
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v = min Lx Ly * 2 := hw
      _ = 2 * min Lx Ly := by rw [Nat.mul_comm]

end QecReproduction
