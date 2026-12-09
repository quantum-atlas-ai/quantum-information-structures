module

/-
# Explicit X-type upper bound for the open-boundary slab

The existing `Open3DSlabXConstruction.olXBand` is already an explicit X-type
logical operator: it is a vertical strip of `min Lx Ly` horizontal edges in
each z layer.  This file packages it as `lineXVec` and records the three facts
needed for an upper bound:

* its weight is `min(Lx,Ly) * Lz`;
* it lies in `ker(olHz)`;
* it is not in the `olHx` row space, via the existing separating Z loop.

Consequently the X distance of the general slab is at most
`min(Lx,Ly) * Lz`.  This is an upper bound only; the matching lower bound is
not proved here.
-/

public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.style.haveILetI false

namespace QecReproduction
namespace SlabUpperBound

open Matrix

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- An explicit X-type logical candidate: the vertical strip from
`olXBand`, containing `min(Lx,Ly)` horizontal edges in every z layer. -/
def lineXVec (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly] :
    OLEdge Lx Ly Lz → ZMod 2 :=
  olXBandVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)

/-- The explicit X candidate has weight `min(Lx,Ly) * Lz`. -/
lemma lineXVec_weight (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly] :
    olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) (lineXVec Lx Ly Lz) =
      min Lx Ly * Lz := by
  classical
  have hsupp : (Finset.univ.filter
      (fun e => lineXVec Lx Ly Lz e ≠ 0)) =
      olXBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) := by
    ext e
    simp [lineXVec, olXBandVec]
  rw [olBitWeight, hsupp, olXBand_card, Nat.mul_comm]

/-- The explicit X candidate has zero Z syndrome. -/
lemma lineXVec_kernel (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec
      (lineXVec Lx Ly Lz) = 0 := by
  simpa [lineXVec] using
    olHz_mul_xBand (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy

/-- The explicit X candidate is not in the `Hx` row space. -/
lemma lineXVec_not_mem_range (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly]
    [NeZero Lz] (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) :
    lineXVec Lx Ly Lz ∉
      LinearMap.range (Matrix.mulVecLin
        (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) := by
  simpa [lineXVec] using
    olXBand_not_stabilizer (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy

/-- Existence of an explicit logical X operator of weight
`min(Lx,Ly) * Lz`, giving the upper bound on the X distance. -/
theorem slab_x_upper_bound (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ v : OLEdge Lx Ly Lz → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 ∧
      v ≠ 0 ∧
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = min Lx Ly * Lz := by
  classical
  letI : NeZero Lz := ⟨by omega⟩
  refine ⟨lineXVec Lx Ly Lz, lineXVec_kernel Lx Ly Lz hLx hLy, ?_,
    lineXVec_not_mem_range Lx Ly Lz hLx hLy, lineXVec_weight Lx Ly Lz⟩
  intro hv
  have hw := lineXVec_weight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
  rw [hv, olBitWeight] at hw
  simp at hw
  have hmin : 0 < min Lx Ly :=
    Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_min.mpr ⟨hLx, hLy⟩)
  have hmul : 0 < min Lx Ly * Lz := Nat.mul_pos hmin (by omega)
  omega

/-- Upper-bound wording: there exists a logical X operator of weight
`min(Lx,Ly) * Lz`, so the X distance is at most this value. -/
theorem slab_dX_le_min_mul_Lz (Lx Ly Lz : Nat) [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ v : OLEdge Lx Ly Lz → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 ∧
      v ≠ 0 ∧
      v ∉ LinearMap.range (Matrix.mulVecLin
        (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = min Lx Ly * Lz :=
  slab_x_upper_bound Lx Ly Lz hLx hLy hLz

end SlabUpperBound
end QecReproduction
