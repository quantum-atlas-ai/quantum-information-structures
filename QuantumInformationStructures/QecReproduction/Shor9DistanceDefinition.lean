module

/-
# Formal Shor9 distance definition

`Shor9Distance.lean` proves that no logical Pauli operator has weight at most
two and exhibits weight-three logical operators.  This file turns that
weight argument into a formal distance definition:

`logicalSet` is the finite set of Pauli vectors with zero syndrome that are not
in the stabilizer set `Sset`; `shor9Distance` is the minimum Pauli weight in
that set.  Thus `shor9Distance = 3` is a theorem about the stabilizer/Pauli
weight distance, not a state-vector or circuit-level distance.

The two weight-three witnesses are `logicalX3 = Z0+Z3+Z6` and
`logicalZ3 = X0+X1+X2`; `omega_logicalX3_logicalZ3` records their nonzero
symplectic pairing, so they represent the X/Z pair of the same logical qubit.

Boundary: this is the fixed Shor nine-qubit stabilizer code in the phase-free
Pauli-vector model.  It does not construct the 512-dimensional encoded space,
a syndrome-measurement circuit, a measurement decoder, gate-level fault
tolerance, or a threshold theorem.
-/

public import QuantumInformationStructures.QecReproduction.Shor9Distance

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace Shor9DistanceDefinition

open PauliSymplectic
open PauliSymplectic.Shor9
open Shor9SingleError
open Shor9Distance

/-- Nonzero-syndrome-excluded Pauli operators: the logical Pauli set. -/
noncomputable def logicalSet : Finset (PauliVec 9) :=
  Finset.univ.filter (fun e => syn e = 0 ∧ e ∉ Sset)

/-- Source contract for `QecReproduction.Shor9DistanceDefinition.logicalX3_mem_logicalSet` with the stated hypotheses. -/
lemma logicalX3_mem_logicalSet : logicalX3 ∈ logicalSet := by
  rw [logicalSet]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, syn_logicalX3, logicalX3_not_mem_Sset⟩

/-- Source contract for `QecReproduction.Shor9DistanceDefinition.logicalSet_nonempty` with the stated hypotheses. -/
lemma logicalSet_nonempty : logicalSet.Nonempty :=
  ⟨logicalX3, logicalX3_mem_logicalSet⟩

/-- Source contract for `QecReproduction.Shor9DistanceDefinition.logicalWeights_nonempty` with the stated hypotheses. -/
lemma logicalWeights_nonempty : (logicalSet.image weight).Nonempty :=
  logicalSet_nonempty.image weight

/-- Minimum Pauli weight among nonzero-syndrome logical Pauli operators. -/
noncomputable def shor9Distance : ℕ :=
  (logicalSet.image weight).min' logicalWeights_nonempty

/-- Source contract for `QecReproduction.Shor9DistanceDefinition.shor9Distance_le_three` with the stated hypotheses. -/
theorem shor9Distance_le_three : shor9Distance ≤ 3 := by
  rw [shor9Distance]
  exact Finset.min'_le _ 3
    (Finset.mem_image.mpr ⟨logicalX3, logicalX3_mem_logicalSet, weight_logicalX3⟩)

/-- Source contract for `QecReproduction.Shor9DistanceDefinition.three_le_shor9Distance` with the stated hypotheses. -/
theorem three_le_shor9Distance : 3 ≤ shor9Distance := by
  rw [shor9Distance]
  apply Finset.le_min'
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
  have heprop : syn e = 0 ∧ e ∉ Sset := (Finset.mem_filter.mp he).2
  by_contra hlt
  have hle : weight e ≤ 2 := by omega
  have hlow : e ∈ weightAtMostTwo :=
    mem_weightAtMostTwo_of_support_card_le_two
      (by simpa [weight_eq_support_card] using hle)
  exact heprop.2 (shor9_no_low_weight_logical e hlow heprop.1)

/-- The formal stabilizer/Pauli-weight distance of Shor9 is three. -/
theorem shor9_distance_eq_three : shor9Distance = 3 :=
  le_antisymm shor9Distance_le_three three_le_shor9Distance

/-- The two explicit weight-three logicals are the X/Z pair of one logical
qubit; their symplectic pairing is one (not zero). -/
theorem logicalX3_logicalZ3_are_paired :
    omega logicalX3 logicalZ3 = 1 :=
  omega_logicalX3_logicalZ3

end Shor9DistanceDefinition
end QecReproduction
