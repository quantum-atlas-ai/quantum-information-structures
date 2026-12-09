module

/-
# Compatibility module for Shor9 generator commutation

`stabilizerOp_comm` and its block-sign helpers now live in
`Shor9SyndromeProjection`.  Keeping them there lets the projector
commutation and syndrome-idempotence lemmas use them without an import cycle.
This module remains as a compatibility import for callers of the old path.
-/

public import QuantumInformationStructures.QecReproduction.Shor9SyndromeProjection

@[expose] public section
