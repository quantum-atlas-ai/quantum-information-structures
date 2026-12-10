module

public import QuantumInformationStructures.PovmMixednessCertification.LikelihoodGap
public import QuantumInformationStructures.VirtualChannelProgramming.CorrelatedBell

/-!
# Consumers of finite certificates for two open questions

The module checks the exported interfaces together.
-/

set_option autoImplicit false

namespace QuantumInformationStructuresTests.ColdPursueCertificatesARegression

open QuantumInformationStructures

public theorem povmMixednessSmallInstance :
    ((3 - 2) + (3 - 2) + (2 - 1) + (2 - 1)) * 2 = (8 : Int) ∧
      ((3 - 2) + (3 - 2) + (2 - 1) + (2 - 1)) * 4 = (16 : Int) :=
  ⟨PovmMixednessCertification.schattenOneNormOneHalf,
    PovmMixednessCertification.traceDistanceOneQuarter⟩

section
open QuantumInformationStructures.VirtualChannelProgramming

public theorem estimatorMinimaxBias (f : Matrix Prog Prog ℚ → ℚ) :
    1 ≤ max |f tauUnnorm - 1| |f sigmaZUnnorm - (-1)| :=
  estimator_minimax_bias f
end

end QuantumInformationStructuresTests.ColdPursueCertificatesARegression
