module

/-
# Complete positivity and Choi trace under Kraus composition

The finite real channel composition in `QuantumChannelKraus.comp` uses

`comp A B (i,j) = B_j * A_i`,

i.e. channel `A` is applied first and `B` second.  This file records three
consequences of the existing one-qubit results:

* `comp_CP_2qubit`: the `id ⊗ Φ` PSD test is preserved by composition;
* `choi_trace_comp`: the exact trace formula for the composite Choi matrix;
* `choiNormalized_trace_one_comp`: if both Kraus families are complete, the
  normalized composite Choi matrix has trace one.

This is the finite real one-qubit matrix version only.  It does not prove a
general CP/Choi equivalence, Stinespring dilation, complex Hilbert-space
theory, or a circuit-level protocol.
-/

public import QuantumInformationStructures.Concepts.QecReproduction.ChannelChoi
public import QuantumInformationStructures.Concepts.QecReproduction.ChannelComposition
public import QuantumInformationStructures.Concepts.QecReproduction.ChannelCompletelyPositive

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace ChannelCPComposition

open ChannelCompletelyPositive
open ChannelChoi
open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms

/-- The finite real `id ⊗ Φ` CP test is preserved by Kraus composition. -/
theorem comp_CP_2qubit {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Matrix (Fin 4) (Fin 4) ℝ) (hρ : IsPSD ρ) :
    IsPSD (∑ i, idApply (comp A B i) ρ) :=
  channelMap_CP_2qubit (comp A B) ρ hρ

/-- The exact trace of the Choi matrix of the composite Kraus family. -/
theorem choi_trace_comp {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (choi (comp A B)).trace =
      ∑ i : Fin (k * l), ∑ a : Fin 2, ∑ b : Fin 2,
        ((comp A B) i) a b * ((comp A B) i) a b := by
  simpa using choi_trace (comp A B)

/-- For two Kraus sets, the normalized composite Choi matrix has trace one. -/
theorem choiNormalized_trace_one_comp {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    (choiNormalized (comp A B)).trace = 1 :=
  choiNormalized_trace_one (comp A B) (isKrausSet_comp A B hA hB)

end ChannelCPComposition
end QecReproduction
