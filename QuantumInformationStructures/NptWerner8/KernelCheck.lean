module

public import QuantumInformationStructures.NptWerner8.BlockData

@[expose] public section

/-! The finite kernel contractions in the phase representatives.

-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace NptWerner8

/-- The one-input Choi contraction as a sum over the diagonal input labels. -/
def contractionEntry (r : Word) (a b : Label) : ℤ :=
  ∑ x : Label, entries 1 r (word x x a b)

/-- The 106 possibly nonzero contraction entries of the representatives vanish. -/
theorem checked_contraction :
    (∀ i : Fin (blockSize 3), contractionEntry (referenceWord 1 3 i) 0 0 = 0) ∧
    (∀ i : Fin (blockSize 4), contractionEntry (referenceWord 1 4 i) 0 1 = 0) ∧
    (∀ i : Fin (blockSize 4), contractionEntry (referenceWord 1 4 i) 1 0 = 0) := by
  decide +kernel

end NptWerner8
