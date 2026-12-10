import QuantumInformationStructures.QFIAttainability
import QuantumInformationStructures.NoisyPauliTesting.NoisyPauliTesting

/-! Integrated consumers retain exact small-instance conclusions and their hypotheses. -/

open QuantumInformationStructures.NoisyPauliTesting
open QuantumInformationStructures.QFIAttainability

example : noisyPauliOneQubitMixtureLR (81 / 100 : ℚ)
    (fun v => if v = 0 then 1 else 0) = 181 / 100 := by
  rw [noisyPauliOneQubitMixtureLR, noisyPauliOneQubitScore_one_round_lambda_one_tenth_zero]
  norm_num

#check round6_estimator_local_unbiased_measured
