import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
import QuantumInformationStructures.StrongEntropyDecomposition.Concentration
import Lean.Util.CollectAxioms

/-! Independent statements using trace relative entropy, partial traces and the operator norm. -/

set_option autoImplicit false
set_option warningAsError true

open Filter Set Matrix
open scoped Topology BigOperators Matrix.Norms.L2Operator ComplexOrder
open QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

namespace StrongEntropyCounterexampleRegression

noncomputable section

private def traceB (P : Mat (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    Mat (Fin 2 × Fin 2 × Fin 2) :=
  fun i j => ∑ b : Fin 2, P (i.1, i.2.1, b, i.2.2) (j.1, j.2.1, b, j.2.2)

private def traceC (P : Mat (Fin 2 × Fin 2 × Fin 2)) : Mat (Fin 2 × Fin 2) :=
  fun i j => ∑ c : Fin 2, P (i.1, i.2, c) (j.1, j.2, c)

private def traceA (P : Mat (Fin 2 × Fin 2 × Fin 2)) : Mat (Fin 2 × Fin 2) :=
  fun i j => ∑ a : Fin 2, P (i.1, a, i.2) (j.1, a, j.2)

private def traceAC (P : Mat (Fin 2 × Fin 2 × Fin 2)) : Mat (Fin 2) :=
  fun i j => ∑ a : Fin 2, ∑ c : Fin 2, P (i, a, c) (j, a, c)

/-- Consumer binding the actual four-qubit states, marginal subtraction and CMI norm. -/
theorem strict_consumer (f : ℝ → ℝ) (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ t : ℝ, 0 < t ∧ |t| ≤ 1/256 ∧
      rho.PosDef ∧ rho.trace = 1 ∧ (sigma t).PosDef ∧ (sigma t).trace = 1 ∧
      rho * sigma t ≠ sigma t * rho ∧
      let R := traceB rho
      let S := traceB (sigma t)
      let RD := traceAC R
      let SD := traceAC S
      let MD : Mat (Fin 2 × Fin 2 × Fin 2) :=
        fun i j => if i.2 = j.2 then CFC.log SD i.1 j.1 else 0
      let MAD : Mat (Fin 2 × Fin 2 × Fin 2) :=
        fun i j => if i.2.2 = j.2.2 then
          CFC.log (traceC S) (i.1, i.2.1) (j.1, j.2.1) else 0
      let MCD : Mat (Fin 2 × Fin 2 × Fin 2) :=
        fun i j => if i.2.1 = j.2.1 then
          CFC.log (traceA S) (i.1, i.2.2) (j.1, j.2.2) else 0
      let h := ‖CFC.log S + MD - MAD - MCD‖
      let F := (rho * (CFC.log rho - CFC.log (sigma t))).trace.re
      let FD := (RD * (CFC.log RD - CFC.log SD)).trace.re
      let FA := (traceC R * (CFC.log (traceC R) - CFC.log (traceC S))).trace.re
      let FC := (traceA R * (CFC.log (traceA R) - CFC.log (traceA S))).trace.re
      0 < h ∧ 0 < F - FD ∧ (F - FC) + (F - FA) < (1 - f h) * (F - FD) :=
  no_vanishing_cmi_correction f hf

/-- Consumer checking both rational bounds on the ratio with the same conditional denominator. -/
theorem strict_ratio_consumer :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < Ffull t - Fd t ∧
      13/16 < ((Ffull t - Fcd t) + (Ffull t - Fad t))/(Ffull t - Fd t) ∧
      ((Ffull t - Fcd t) + (Ffull t - Fad t))/(Ffull t - Fd t) < 409/500 := by
  filter_upwards [four_qubit_strict] with t ht
  exact ht.2.2.2.2.2.2.2.2

/-- Check the same witness has a uniform spectral floor and unequal conditioning marginals. -/
theorem strict_spectral_consumer {t : ℝ} (ht : |t| ≤ 1/256) :
    (sigma t - (7/32768 : ℝ) • (1 : Mat (Fin 2 × Fin 2 × Fin 2 × Fin 2))).PosDef ∧
      traceAC (traceB (sigma t)) = (1/2 : ℝ) • (1 : Mat (Fin 2)) ∧
      traceAC (traceB rho) ≠ traceAC (traceB (sigma t)) := by
  have hS : traceAC (traceB (sigma t)) = refD := by
    change partialAD_A (partialC (partialB (sigma t))) = refD
    rw [partialB_sigma, partialC_refs, partialAD_A_refs]
  have hR : traceAC (traceB rho) = inputD := by
    change partialAD_A (partialC (partialB rho)) = inputD
    rw [partialB_rho, partialC_inputs, partialAD_A_inputs]
  refine ⟨sigma_uniform_floor ht, ?_, ?_⟩
  · rw [hS]
    ext i j
    by_cases h : i = j <;> simp [refD, h]
  · rw [hS, hR]
    intro h
    have h₀ := congrArg (fun M : Mat (Fin 2) => (M 0 0).re) h
    norm_num [inputD, refD, q] at h₀

#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.coefficient_bounds
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.sigma_uniform_floor
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.Dabc_eq
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.Dab_add_Dbc_eq
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.cmiMatrix_eq
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.defect_tendsto_right
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.four_qubit_strict
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.no_vanishing_cmi_correction
#print axioms strict_consumer
#print axioms strict_ratio_consumer
#print axioms strict_spectral_consumer
#print axioms QuantumInformationStructures.StrongEntropyDecomposition.concentration_bounds

end

end StrongEntropyCounterexampleRegression

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumInformationStructures.StrongEntropyDecomposition
  let consumerRoot := `StrongEntropyCounterexampleRegression
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    let isProof := source.any fun moduleName =>
      (proofRoot ++ `Counterexample).isPrefixOf moduleName ||
        moduleName == proofRoot ++ `Concentration
    unless isProof || consumerRoot.isPrefixOf (privateToUserName name) do
      continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
