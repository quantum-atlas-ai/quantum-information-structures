import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.ConcentrationBridge
import Lean.Util.CollectAxioms

/-! Independent consumers of the state, scalar interpolation and matrix algebra lemmas. -/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace RealInnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator ComplexOrder
open StrongEntropyStateBridge HermitianMat

namespace P07StateConsumer

noncomputable section

variable {A B C D : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- Compute relative entropy by the real trace of the density times the log difference. -/
private def traceRelative {I : Type} [Fintype I] [DecidableEq I] (R P : MState I) : ℝ :=
  (R.M.mat * (R.M.log.mat - P.M.log.mat)).trace.re

/-- Compute the defect by extending the three marginal logarithms by identities. -/
private def cmiDefect (P : MState (A × D × C)) : ℝ :=
  ‖(P.M.log + (1 : HermitianMat A ℂ) ⊗ₖ
    (P.traceLeft.traceRight.M.log ⊗ₖ (1 : HermitianMat C ℂ)) -
    (P.assoc'.traceRight.M.log ⊗ₖ (1 : HermitianMat C ℂ)).reindex
      (Equiv.prodAssoc A D C) -
    (1 : HermitianMat A ℂ) ⊗ₖ P.traceLeft.M.log).mat‖

/-- Trace-log data processing from arbitrary four-party mixed states to ACD and D. -/
theorem strict_data_processing (R P : MState (B × (A × D × C))) (hP : P.M.mat.PosDef) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := traceRelative R P
    let Facd := traceRelative S Q
    let Fd := traceRelative S.traceLeft.traceRight Q.traceLeft.traceRight
    0 ≤ Fd ∧ Fd ≤ Facd ∧ Facd ≤ F := by
  exact four_party_data_processing R P hP

/-- For any positive conditional denominator, a fixed deficit implies the entropy-cost and
CMI bound by the actual reference defect. -/
theorem strict_deficit_cmi (R P : MState (B × (A × D × C))) (δ : ℝ) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := traceRelative R P
    let Facd := traceRelative S Q
    let Fd := traceRelative S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := traceRelative S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := traceRelative S.traceLeft Q.traceLeft
    let G := F - Fd
    let N := 2 * F - Fad - Fcd
    0 < G → N / G ≤ 1 - δ →
      δ * G + (F - Facd) +
        (Sᵥₙ S.assoc'.traceRight + Sᵥₙ S.traceLeft - Sᵥₙ S - Sᵥₙ S.traceLeft.traceRight) ≤
        cmiDefect Q := by
  exact four_party_deficit_cmi R P δ

/-- The relative entropy decomposition bound at zero reference defect. -/
theorem strict_zero_defect (R P : MState (B × (A × D × C))) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := traceRelative R P
    let Facd := traceRelative S Q
    let Fd := traceRelative S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := traceRelative S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := traceRelative S.traceLeft Q.traceLeft
    cmiDefect Q = 0 → F - Facd ≤ (2 * F - Fad - Fcd) - (F - Fd) := by
  exact four_party_zero_defect R P

/-- The general-state square-root bound with the four trace-log expressions and
the literal defect, with singular input states included. -/
theorem strict_sqrt_estimate (R P : MState (B × (A × D × C))) {m : ℝ}
    (hm : 0 < m)
    (hfloor : m • (1 : HermitianMat (A × D × C) ℂ) ≤ P.traceLeft.M)
    (hsmall : cmiDefect P.traceLeft ≤ 1) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := traceRelative R P
    let Facd := traceRelative S Q
    let Fd := traceRelative S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := traceRelative S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := traceRelative S.traceLeft Q.traceLeft
    (F - Facd) - (8/m^2 + 8/(3*m)) * Real.sqrt (cmiDefect Q) * Facd ≤
      (2 * F - Fad - Fcd) - (F - Fd) := by
  exact four_party_sqrt_estimate R P hm hfloor hsmall

/-- A positive decomposition deficit forces concentration in the conditioning system
for arbitrary quadruples of finite quantum systems. -/
theorem strict_concentration_consumer (R P : MState (B × (A × D × C))) {m δ : ℝ}
    (hP : P.M.mat.PosDef) (hm : 0 < m)
    (hfloor : m • (1 : HermitianMat (A × D × C) ℂ) ≤ P.traceLeft.M)
    (hsmall : cmiDefect P.traceLeft ≤ 1) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := traceRelative R P
    let Facd := traceRelative S Q
    let Fd := traceRelative S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := traceRelative S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := traceRelative S.traceLeft Q.traceLeft
    let G := F - Fd
    let N := 2 * F - Fad - Fcd
    let coeff := (8/m^2 + 8/(3*m)) * Real.sqrt (cmiDefect Q) / δ
    0 < G → 0 < δ → N/G ≤ 1-δ →
      0 ≤ G/F ∧ G/F ≤ coeff ∧
        0 ≤ (Facd - Fd)/Facd ∧ (Facd - Fd)/Facd ≤ coeff := by
  exact four_party_concentration R P hP hm hfloor hsmall

#print axioms divergence_eq
#print axioms divergence_nonneg
#print axioms divergence_traceLeft_le
#print axioms divergence_traceRight_le
#print axioms marginal_defect_identity
#print axioms defect_expectation_le
#print axioms marginal_unscaled_bound
#print axioms four_party_data_processing
#print axioms four_party_unscaled_bound
#print axioms four_party_zero_defect
#print axioms four_party_deficit_cmi
#print axioms symmetric_secant_bound
#print axioms signed_ray_bound
#print axioms resolvent_cubic_identity
#print axioms resolvent_trace_factor_le
#print axioms inverse_norm_le_inv_floor
#print axioms relative_resolvent_cubic
#print axioms logApprox_divergence_eq
#print axioms tendsto_logApprox_divergence
#print axioms linear_coefficient_primitive
#print axioms fourth_kernel_integral_le
#print axioms integrable_kernel
#print axioms trace_log_cubic_remainder
#print axioms traceNorm_traceLeft_le
#print axioms traceNorm_traceRight_le
#print axioms affine_floor
#print axioms bernoulli_pinsker
#print axioms quantum_pinsker
#print axioms tripartite_estimate
#print axioms four_party_sqrt_estimate
#print axioms four_party_concentration
#print axioms strict_data_processing
#print axioms strict_deficit_cmi
#print axioms strict_zero_defect
#print axioms strict_sqrt_estimate
#print axioms strict_concentration_consumer

end
end P07StateConsumer

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumInformationStructures.StrongEntropyDecomposition.GeneralState
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    unless source.any proofRoot.isPrefixOf || (`P07StateConsumer).isPrefixOf (privateToUserName name) do
      continue
    checked := checked + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
  if checked == 0 then
    throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
