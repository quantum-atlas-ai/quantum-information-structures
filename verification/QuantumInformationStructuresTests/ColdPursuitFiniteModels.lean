module

public import QuantumInformationStructures.AmeEightQuquarts.DiagonalMarginal

namespace QuantumInformationStructuresTests.ColdPursuitFiniteModels

open QuantumInformationStructures

public theorem fourPartyMarginal : AmeEightQuquarts.rangeSum (4 ^ 4)
    (fun z => AmeEightQuquarts.raw (4 ^ 4 * z)) = 1 :=
  AmeEightQuquarts.diagonal_identity_marginal_obstruction.2.1

end QuantumInformationStructuresTests.ColdPursuitFiniteModels
