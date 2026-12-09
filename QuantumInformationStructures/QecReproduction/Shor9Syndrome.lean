module

/-
# Shor9 single-X syndrome table and block orthogonality

This file records the six Z-type Shor9 checks as supports on the nine qubits,
defines the support-based single-X syndrome, and proves that the nine one-qubit
X positions have pairwise distinct six-bit syndromes.

It also proves the 8-dimensional block orthogonality needed for a future
512-dimensional state-vector proof: a single block `X` error is orthogonal to
`blockPlus`, and two distinct single-qubit block X errors are mutually
orthogonal on `blockPlus`.

The remaining 512-dimensional step is **not** included: this file does not yet
prove that `Xop q shor0` equals the corresponding tensor-factor state for every
q, nor the general syndrome-projector orthogonality theorem
`Xop_orthogonal_of_syndrome_ne`.  That gap is recorded in the result docs.
No correction circuit, measurement circuit, or logical superposition is claimed.
-/

public import QuantumInformationStructures.QecReproduction.Shor9PauliAction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace Shor9Syndrome

open Shor9PauliAction
open Shor9EncodedStates
open PhaseFlipCircuit

/-- Supports of the six Z-type Shor9 checks on the nine qubits. -/
def zSupport : Fin 6 → Finset (Fin 9)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {3, 4}
  | 3 => {4, 5}
  | 4 => {6, 7}
  | 5 => {7, 8}

/-- The six-bit support syndrome of a single X error at `q`. -/
def XerrorSyndrome (q : Fin 9) : Fin 6 → Bool :=
  fun g => decide (q ∈ zSupport g)

/-- The nine single-qubit X positions have pairwise distinct syndromes. -/
theorem XerrorSyndrome_injective : Function.Injective XerrorSyndrome := by
  decide

/-- A single block X error is orthogonal to the GHZ plus block. -/
lemma blockPlus_Xop8_inner (q : Fin 3) :
    inner8 (Xop8 q blockPlus) blockPlus = 0 := by
  fin_cases q <;> simp [Xop8, flip3, bits3, idx3, bitVal, blockPlus, inner8,
    Fin.sum_univ_eight, s2_sq]

/-- Distinct single-qubit block X errors are orthogonal on the GHZ plus block. -/
lemma blockPlus_Xop8_Xop8_inner (q r : Fin 3) (h : q ≠ r) :
    inner8 (Xop8 q blockPlus) (Xop8 r blockPlus) = 0 := by
  fin_cases q <;> fin_cases r <;> simp [Xop8, flip3, bits3, idx3, bitVal,
    blockPlus, inner8, Fin.sum_univ_eight, s2_sq] <;> try contradiction

end Shor9Syndrome
end QecReproduction
