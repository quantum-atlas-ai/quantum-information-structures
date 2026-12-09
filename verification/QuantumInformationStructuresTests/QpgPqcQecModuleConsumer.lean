module

import QuantumInformationStructures.Concepts.QecReproduction.ChannelCPComposition
import QuantumInformationStructures.Concepts.QecReproduction.FiniteProbability
import QuantumInformationStructures.QecReproduction.CssDecoderCorrectness

/-! Public theorem access and definitional reduction from an independent module. -/

set_option autoImplicit false

open scoped BigOperators

#check QecReproduction.ChannelCPComposition.choiNormalized_trace_one_comp
#check QecReproduction.css_sameSyndrome_stabilizer_of_weight_le

example {α : Type} [Fintype α] (w : α → ℝ) (E : Finset α) :
    QecReproduction.FiniteProbability.probOf w E = ∑ i ∈ E, w i :=
  rfl
