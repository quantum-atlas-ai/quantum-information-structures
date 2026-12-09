module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A local mixed-Pauli ZXXZ d=3 layer

This file is intentionally **not** an import of Frozen's CSS modules and does
not modify Frozen.  It defines the local mixed-check interface from
`zxxz-frozen-bridge-design.md` and proves finite facts for the ZXXZ d=3 table.

The finite table is phase-free: a mixed check is a pair of X/Z supports with a
shared row index.  The syndrome is one bit per check,
`hX_i · z + hZ_i · x`, as in the user-space `qec_repro.mixed_pauli` layer.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproductionMixed

open Matrix

abbrev F2 := ZMod 2

/-- Mixed-Pauli check table with one shared row index for hX and hZ. -/
structure MixedPauliData (n m : Nat) where
  hX : Matrix (Fin m) (Fin n) F2
  hZ : Matrix (Fin m) (Fin n) F2
  hcomm : hX * hZᵀ + hZ * hXᵀ = 0

namespace MixedPauliData

variable {n m : Nat}

/-- Mixed syndrome of a phase-free Pauli label `(x,z)`. -/
def syndrome (c : MixedPauliData n m) (x z : Fin n → F2) : Fin m → F2 :=
  c.hX *ᵥ z + c.hZ *ᵥ x

/-- Phase-free mixed stabilizer-label membership. -/
def IsStabilizerLabel (c : MixedPauliData n m) (x z : Fin n → F2) : Prop :=
  ∃ a : Fin m → F2, x = c.hXᵀ *ᵥ a ∧ z = c.hZᵀ *ᵥ a

end MixedPauliData

/-- X supports of the eight ZXXZ d=3 checks (row-major). -/
def zxxzHX : Matrix (Fin 8) (Fin 9) F2 :=
  !![1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- Z supports of the eight ZXXZ d=3 checks (same row index as `zxxzHX`). -/
def zxxzHZ : Matrix (Fin 8) (Fin 9) F2 :=
  !![0, 1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Source contract for `QecReproductionMixed.zxxz_comm` with the stated hypotheses. -/
theorem zxxz_comm : zxxzHX * zxxzHZᵀ + zxxzHZ * zxxzHXᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The finite ZXXZ d=3 mixed-Pauli instance. -/
def zxxzMixed : MixedPauliData 9 8 where
  hX := zxxzHX
  hZ := zxxzHZ
  hcomm := zxxz_comm

example : zxxzMixed.hX = zxxzHX := rfl
example : zxxzMixed.hZ = zxxzHZ := rfl
example : zxxzMixed.hcomm = zxxz_comm := rfl

/-- Every listed check row is a mixed stabilizer label, via its own basis
coefficient. -/
theorem zxxz_row_isStabilizer (i : Fin 8) :
    zxxzMixed.IsStabilizerLabel (zxxzHX.row i) (zxxzHZ.row i) := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · ext q
    simp [zxxzMixed, zxxzHX, zxxzHZ, Matrix.mulVec, dotProduct, Pi.single_apply]
  · ext q
    simp [zxxzMixed, zxxzHX, zxxzHZ, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A concrete finite syndrome: the X error on qubit 0 has one nonzero check
bit in the listed ZXXZ table. -/
example :
    zxxzMixed.syndrome (Pi.single (0 : Fin 9) 1) 0 =
      fun i : Fin 8 => if i = 6 then 1 else 0 := by
  ext i
  fin_cases i <;> decide

end QecReproductionMixed
