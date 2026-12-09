import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalSeed
import Mathlib.Tactic.NormNum
import Mathlib.Util.AssertNoSorry
import Lean.Util.CollectAxioms
import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Decision
import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.CoherentTarget
import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Grid

set_option autoImplicit false
set_option warningAsError true

namespace TolerantHypergraphCertificationConsumer.Disjoint

open HypergraphCert Filter Topology

/-- A finite decision tree must draw linearly many copies in expectation. -/
theorem strict_finite_consumer (m : ℕ) (hm : 0 < m) (t : Protocol m [])
    (hy : 2 / 3 ≤ t.run.y) (hn : 2 / 3 ≤ t.run.rn) :
    (1175 : ℝ) * m / 16 ≤ t.run.cost :=
  finite_copy_lower_bound hm t hy hn

/-- The explicit degree-one family forces linear expected draws even at random stopping times. -/
theorem strict_stopping_consumer (m : ℕ) (hm : 0 < m) (π : Policy m)
    (halt : π.StopsAlmostSurely) (yes no : ℝ)
    (hy : Tendsto (fun k => (π.cap false k).run.y) atTop (𝓝 yes))
    (hn : Tendsto (fun k => (π.cap true k).run.rn) atTop (𝓝 no))
    (hy₂ : 2 / 3 ≤ yes) (hn₂ : 2 / 3 ≤ no) :
    (∀ v : Vertex m, degree v = 1) ∧
    (∀ b : Fin m, (edge b).card = 3) ∧
    fidelity m yesWeight = 19 / 20 ∧ fidelity m noWeight = 47 / 50 ∧
    ENNReal.ofReal (1175 * (Fintype.card (Vertex m) : ℝ) / 48) ≤ π.expectedCopies :=
  tolerant_hypergraph_phase_certification hm π halt hy hn hy₂ hn₂

open HypergraphCert.Physical in
/-- The physical contract starts with density matrices and a single Lüders controller. -/
theorem strict_physical_consumer (m : ℕ) (hm : 0 < m) (p : Controller m)
    (halt : ∀ b, physicalStopsAS hm p b)
    (success : ∀ b, (2 : ℝ) / 3 ≤ physicalSuccess hm p b) :
    (∀ v : Vertex m, degree v = 1) ∧
    (∀ t : Fin m, (edge t).card = 3) ∧
    ((targetProjector m * (hardDensity hm true).val).trace.re = 19 / 20) ∧
    ((targetProjector m * (hardDensity hm false).val).trace.re = 47 / 50) ∧
    ENNReal.ofReal (1175 * (Fintype.card (Vertex m) : ℝ) / 48) ≤
      physicalExpectedCopies hm p := by
  refine ⟨degree_one, edge_card, ?_, ?_, physical_copy_lower_bound hm p halt success⟩
  · rw [trace_target_hardDensity, show weight true = yesWeight from rfl, (hard_fidelities hm).1]
    norm_num
  · rw [trace_target_hardDensity, show weight false = noWeight from rfl, (hard_fidelities hm).2]
    norm_num

open HypergraphCert.Physical in
/-- The same bound applies when the policy's choices use a private probability space. -/
theorem strict_seeded_consumer {Ω : Type} [MeasurableSpace Ω] (m : ℕ) (hm : 0 < m)
    (p : SeededController Ω m)
    (halt : ∀ b, physicalStopsAS hm p.controller b)
    (success : ∀ b, (2 : ℝ) / 3 ≤ physicalSuccess hm p.controller b) :
    ENNReal.ofReal (1175 * (Fintype.card (Vertex m) : ℝ) / 48) ≤
      physicalExpectedCopies hm p.controller :=
  (strict_physical_consumer m hm p.controller halt success).2.2.2.2

assert_no_sorry HypergraphCert.Physical.trace_target_hardDensity
assert_no_sorry HypergraphCert.Physical.copyBranchMass_sandwich
assert_no_sorry HypergraphCert.Physical.copyKraus_update
assert_no_sorry HypergraphCert.Physical.compile_cap_run
assert_no_sorry HypergraphCert.Physical.compile_expectedCopies
assert_no_sorry HypergraphCert.Physical.physical_copy_lower_bound
assert_no_sorry HypergraphCert.Physical.SeededController.branch_mass
assert_no_sorry strict_physical_consumer
assert_no_sorry strict_seeded_consumer

#print axioms HypergraphCert.Physical.block_trace
#print axioms HypergraphCert.Physical.trace_target_hardDensity
#print axioms HypergraphCert.Physical.copyBranchMass_sandwich
#print axioms HypergraphCert.Physical.copyBranchMass_hard
#print axioms HypergraphCert.Physical.copyKraus_update
#print axioms HypergraphCert.Physical.compile_cap_run
#print axioms HypergraphCert.Physical.compile_expectedCopies
#print axioms HypergraphCert.Physical.compile_stopsAS
#print axioms HypergraphCert.Physical.physical_copy_lower_bound
#print axioms HypergraphCert.Physical.SeededController.branch_mass
#print axioms strict_physical_consumer
#print axioms strict_seeded_consumer

assert_no_sorry bornRat_eq_amplitude
assert_no_sorry block_bounds
assert_no_sorry block_split
assert_no_sorry syndrome_orthogonal
assert_no_sorry physical_path_masses
assert_no_sorry pauli_repeat_probability
assert_no_sorry Protocol.information
assert_no_sorry strict_finite_consumer
assert_no_sorry finite_worst_case_lower_bound
assert_no_sorry strict_stopping_consumer

#print axioms bornRat_eq_amplitude
#print axioms block_bounds
#print axioms block_split
#print axioms syndrome_orthogonal
#print axioms physical_path_masses
#print axioms pauli_repeat_probability
#print axioms Protocol.information
#print axioms finite_copy_lower_bound
#print axioms finite_worst_case_lower_bound
#print axioms stopping_copy_lower_bound
#print axioms tolerant_hypergraph_phase_certification
#print axioms strict_finite_consumer
#print axioms strict_stopping_consumer

end TolerantHypergraphCertificationConsumer.Disjoint

namespace TolerantHypergraphCertificationConsumer.Mixed

open HypergraphS147
open HypergraphS147.Information
open Filter Topology
open scoped ENNReal

noncomputable section

/-- The fixed-budget protocol rejects a YES Gram mixture with probability at most one third. -/
theorem yes_error {m k d : ℕ} (ρ : MixedState m k d) (h : (19 / 20 : ℝ) ≤ fidelity ρ) :
    eventMass (recordMass ρ) (2000000 * (m + 1))
      (fun r => statisticSum recordScore r < ((2000000 * (m + 1) : ℕ) : ℝ) * cutoff) ≤ 1 / 3 :=
  (degree_one_certification ρ).1 h

/-- The same fixed-budget protocol accepts a NO Gram mixture with probability at most one third. -/
theorem no_error {m k d : ℕ} (ρ : MixedState m k d) (h : fidelity ρ ≤ (47 / 50 : ℝ)) :
    eventMass (recordMass ρ) (2000000 * (m + 1))
      (fun r => ((2000000 * (m + 1) : ℕ) : ℝ) * cutoff ≤ statisticSum recordScore r) ≤ 1 / 3 :=
  (degree_one_certification ρ).2 h

/-- The measured record has the stated fidelity bias and second moment bounds. -/
theorem moments {m k d : ℕ} (ρ : MixedState m k d) :
    |expect ρ recordScore - fidelity ρ| ≤ (1 - fidelity ρ) / 49 ∧
    expect ρ (fun r => recordScore r ^ 2) ≤ 397 / 72 + (729 / 224) * (m : ℝ) :=
  mixed_moment_bounds ρ

/-- The two-hub family is connected for every positive block count. -/
theorem connected {m : ℕ} (hm : 0 < m) (u v : Connected.Vertex m) :
    Relation.ReflTransGen Connected.Adj u v :=
  Connected.connected hm u v

/-- The maximum degree of the connected family is exactly the greater of two and the block count. -/
theorem maximum_degree {m : ℕ} (hm : 0 < m) :
    (∀ v : Connected.Vertex m, Connected.degree v ≤ max 2 m) ∧
    (∃ v : Connected.Vertex m, Connected.degree v = max 2 m) :=
  Connected.maximum_degree hm

/-- The two explicit connected mixtures reach the two promise thresholds. -/
theorem hard_fidelities : Connected.mixtureFidelity (1 / 4) = 19 / 20 ∧
    Connected.mixtureFidelity 0 = 47 / 50 :=
  Connected.hard_fidelities

/-- Every successful finite decision tree on the connected family has linear YES draw cost. -/
theorem finite_lower_bound {m : ℕ} (hm : 0 < m)
    (π : Protocol (Connected.connectedTrial hm (Connected.coherentTarget m)) [])
    (hy : 2 / 3 ≤ π.run.y) (hn : 2 / 3 ≤ π.run.rn) :
    (75 / 64 : ℝ) * (m : ℝ) ≤ π.run.cost := by
  have h := Connected.coherent_connected_lower_bound hm π hy hn
  rw [div_mul_eq_mul_div]
  exact h

/-- The connected lower bound extends to almost surely stopping policies. -/
theorem stopping_lower_bound {m : ℕ} (hm : 0 < m)
    (π : Policy (Connected.connectedTrial hm (Connected.coherentTarget m))) (halt : π.StopsAlmostSurely)
    {yes no : ℝ}
    (hy : Tendsto (fun k => (π.cap false k).run.y) atTop (𝓝 yes))
    (hn : Tendsto (fun k => (π.cap true k).run.rn) atTop (𝓝 no))
    (hy₂ : 2 / 3 ≤ yes) (hn₂ : 2 / 3 ≤ no) :
    ENNReal.ofReal (75 * (m : ℝ) / 64) ≤ π.expectedCopies :=
  Connected.coherent_stopping_lower_bound hm π halt hy hn hy₂ hn₂

/-- The rejected readout refutes denominator 56 and is integral after scaling by 52. -/
theorem grid_counterexample : (56 * (-11 / 13 : ℚ)).den = 13 ∧ (52 * (-11 / 13 : ℚ)).den = 1 :=
  rejected_grid_correction

#print axioms readout_moments
#print axioms ccz_orthogonal
#print axioms tensor_moments
#print axioms mixed_moment_bounds
#print axioms degree_one_certification
#print axioms Connected.connected
#print axioms Connected.maximum_degree
#print axioms Connected.hard_fidelities
#print axioms Connected.parity_replacement_weights
#print axioms Connected.coherentTarget
#print axioms Connected.coherent_connected_lower_bound
#print axioms Connected.coherent_stopping_lower_bound
#print axioms weights_grid
#print axioms rejected_grid_correction
#print axioms yes_error
#print axioms no_error
#print axioms moments
#print axioms connected
#print axioms maximum_degree
#print axioms hard_fidelities
#print axioms finite_lower_bound
#print axioms stopping_lower_bound
#print axioms grid_counterexample

end
end TolerantHypergraphCertificationConsumer.Mixed

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumInformationStructures.TolerantHypergraphCertification
  let consumerRoot := `TolerantHypergraphCertificationConsumer
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    unless source.any (proofRoot.isPrefixOf ·) || consumerRoot.isPrefixOf name do continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
