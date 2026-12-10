module

public import QuantumInformationStructures.JointControlRobustnessComplexity.Reduction
public import QuantumInformationStructures.JointControlRobustnessComplexity.Diagonals
import Mathlib.Tactic.NormNum.Ineq
import Lean.Util.CollectAxioms

/-! Independent statement-level consumer for the S107 core. -/

set_option autoImplicit false
set_option warningAsError true

public section

namespace JointControlRobustnessComplexityConsumer

open QuantumInformationStructures.JointControlRobustnessComplexity
open scoped BigOperators

/-- Test the four-vertex claimed endpoint at the literal rational threshold and half-gap. -/
theorem shared_ball_endpoint :
    (∀ a b c d : ℝ, a^2+b^2+c^2+d^2 ≤ 1 →
      (3623/4320 : ℝ)+1/1440 ≤ fidelity .path a b c d) ∧
    (∃ a b c d : ℝ, a^2+b^2+c^2+d^2 ≤ 1 ∧
      fidelity .star a b c d ≤ (3623/4320 : ℝ)-1/1440) ∧
    (∀ g : FourGraph, fidelity g 0 0 0 0 = 1 ∧ (3623/4320 : ℝ)+1/1440 ≤ 1) ∧
    (∀ g : FourGraph, ∀ j : Fin 4, ∀ s : ℝ, s^2 ≤ 1 →
      fidelity g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3) =
        1 - 12*(1-Real.cos s)/36 ∧
      (3623/4320 : ℝ)+1/1440 ≤ fidelity g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [squareNorm, threshold, margin] using path_safe
  · simpa only [squareNorm, threshold, margin] using star_unsafe
  · intro g
    exact ⟨nominal g, by norm_num⟩
  · intro g j s h
    exact ⟨axis_formula g j s h, axis_above_gap g j s h⟩

open scoped Matrix.Norms.L2Operator in
/-- Verify the physical coefficients meet the frozen matrix constraints. -/
theorem diagonal_endpoint (g : FourGraph) (j : Fin 4) :
    (signedRows g).length = 36 ∧ ((signedRows g).filter (fun u => u j != 0)).length = 12 ∧
    (drive g j).IsHermitian ∧ ‖drive g j‖ ≤ 1 ∧
    (∀ a b c d : ℝ, (signedRows g).map (evaluateRow a b c d) =
      pairedPhases (phaseReps g a b c d)) :=
  ⟨signedRows_length g, signed_row_count g j, drive_hermitian g j, drive_norm g j,
    signed_rows_evaluate g⟩

/-- Use the exact rational-point validity check with signed integer numerators. -/
theorem integer_ball_endpoint {m b : ℕ} (u : Fin m → ℤ) (p q : ℤ) (hq : 0 < q) :
    (∑ i, ((u i : ℝ)/(2 : ℝ)^b)^2) ≤ ((p : ℝ)/(q : ℝ))^2 ↔
      q^2 * (∑ i, u i ^ 2) ≤ p^2 * (2 : ℤ)^(2*b) := by
  simpa only [normSq, decode] using rational_ball_check (b := b) u p q hq

/-- The explicit input-size precision suffices even when the duration is exponentially large. -/
theorem linear_precision_endpoint (N K m : ℕ) (time γ : ℝ)
    (hK : K ≤ 2^N) (hm : m ≤ 2^N) (ht : 0 ≤ time) (hTime : time ≤ (2 : ℝ)^N)
    (hγ : 1/(2 : ℝ)^N ≤ γ) :
    (K : ℝ)*time*(m : ℝ)/(2 : ℝ)^(4*N+2) ≤ γ/4 :=
  precision_from_input_bits N K m time γ hK hm ht hTime hγ

/-- Consume the real-norm and evaluator guarantees as a literal two-sided threshold contract. -/
theorem certificate_endpoint {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (approx : ℕ → (Fin m → ℤ) → ℝ)
    (r T f γ : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hLip : ∀ x y : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 → (∑ i, y i^2) ≤ r^2 →
      |F y - F x| ≤ T * ∑ i, |y i-x i|)
    (hEval : ∀ b (u : Fin m → ℤ), (∑ i, ((u i : ℝ)/(2 : ℝ)^b)^2) ≤ r^2 →
      |approx b u - F (fun i => (u i : ℝ)/(2 : ℝ)^b)| ≤ γ/4) :
    ((∃ x : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 ∧ F x ≤ f-γ) →
      ∃ (b : ℕ) (u : Fin m → ℤ), T*(m : ℝ)/(2 : ℝ)^b ≤ γ/4 ∧
        (∑ i, ((u i : ℝ)/(2 : ℝ)^b)^2) ≤ r^2 ∧
        (∀ i, (u i).natAbs < 2^(b+1)) ∧ approx b u ≤ f-γ/2) ∧
    ((∀ x : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 → f+γ ≤ F x) → ∀ b (u : Fin m → ℤ),
      (∑ i, ((u i : ℝ)/(2 : ℝ)^b)^2) ≤ r^2 → f < approx b u) := by
  simpa only [normSq, decode] using dyadic_acceptance F approx r T f γ hr₀ hr₁ hT hγ hLip hEval

/-- Instantiate the fixed precision and signed numerator bound from the explicit input size. -/
theorem bit_bounded_endpoint {m : ℕ} (N K : ℕ) (F : (Fin m → ℝ) → ℝ)
    (approx : (Fin m → ℤ) → ℝ) (r Δ f γ : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ (2 : ℝ)^N)
    (hK : K ≤ 2^N) (hm : m ≤ 2^N) (hγ : 1 / (2 : ℝ)^N ≤ γ)
    (hLip : ∀ x y : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 → (∑ i, y i^2) ≤ r^2 →
      |F y - F x| ≤ (K : ℝ) * Δ * ∑ i, |y i - x i|)
    (hEval : ∀ u : Fin m → ℤ, (∑ i, ((u i : ℝ) / (2 : ℝ)^(4*N+2))^2) ≤ r^2 →
      |approx u - F (fun i => (u i : ℝ) / (2 : ℝ)^(4*N+2))| ≤ γ/4) :
    ((∃ x : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 ∧ F x ≤ f-γ) →
      ∃ u : Fin m → ℤ, (∑ i, ((u i : ℝ) / (2 : ℝ)^(4*N+2))^2) ≤ r^2 ∧
        (∀ i, (u i).natAbs < 2^(4*N+3)) ∧ approx u ≤ f-γ/2) ∧
    ((∀ x : Fin m → ℝ, (∑ i, x i^2) ≤ r^2 → f+γ ≤ F x) → ∀ u : Fin m → ℤ,
      (∑ i, ((u i : ℝ) / (2 : ℝ)^(4*N+2))^2) ≤ r^2 → f < approx u) := by
  simpa only [normSq, decode] using
    bit_bounded_acceptance N K F approx r Δ f γ hr₀ hr₁ hΔ₀ hΔ hK hm hγ hLip hEval

/-- Independently state the target promise directions, including the polarity of SAT. -/
theorem reduction_endpoint (P Q : Promise) (sat : List Bool → Prop)
    (hSat : NPCompleteSource sat) (hCompose : WordPolyComposition) (enc : List Bool → List Bool)
    (hPoly : Nonempty (Turing.TM2ComputableInPolyTime id id enc))
    (hYes : ∀ x, sat x → Q.no (enc x)) (hNo : ∀ x, ¬sat x → Q.yes (enc x))
    (hSource : ∃ L, InNP L ∧ (∀ x, P.no x → L x) ∧ (∀ x, P.yes x → ¬L x)) :
    ∃ r : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id r) ∧
      (∀ x, P.yes x → Q.yes (r x)) ∧ (∀ x, P.no x → Q.no (r x)) :=
  promise_hardness Q sat hSat hCompose enc hPoly hYes hNo P hSource

/-- Consume the verifier in the opposite, membership, half of the complexity classification. -/
theorem membership_endpoint (P : Promise) (p : Polynomial ℕ) (v : List Bool × List Bool → Bool)
    (hPoly : Nonempty (Turing.TM2ComputableInPolyTime certificateEncoding (fun x => [x]) v))
    (hNo : ∀ x, P.no x → ∃ c : List Bool, c.length ≤ p.eval x.length ∧ v (x,c) = true)
    (hYes : ∀ x, P.yes x → ∀ c : List Bool, c.length ≤ p.eval x.length → v (x,c) ≠ true) :
    ∃ L, InNP L ∧ (∀ x, P.no x → L x) ∧ (∀ x, P.yes x → ¬ L x) :=
  promise_membership P p v hPoly hNo hYes

/-- Apply the literal SAFE and UNSAFE cutoffs to the exponentials of the actual drive sums. -/
theorem physical_endpoint :
    let amplitude (g : FourGraph) (a b c d : ℝ) :=
      ‖Matrix.trace (NormedSpace.exp ((-Complex.I) •
        ((a : ℂ) • drive g 0 + (b : ℂ) • drive g 1 +
          (c : ℂ) • drive g 2 + (d : ℂ) • drive g 3)))‖ / 36
    (∀ a b c d : ℝ, a^2 + b^2 + c^2 + d^2 ≤ 1 →
      (3623/4320 : ℝ) + 1/1440 ≤ amplitude .path a b c d) ∧
    (∃ a b c d : ℝ, a^2 + b^2 + c^2 + d^2 ≤ 1 ∧
      amplitude .star a b c d ≤ (3623/4320 : ℝ) - 1/1440) ∧
    (∀ g : FourGraph, amplitude g 0 0 0 0 = 1 ∧ (3623/4320 : ℝ) + 1/1440 ≤ 1) ∧
    (∀ (g : FourGraph) (j : Fin 4) (s : ℝ), s^2 ≤ 1 →
      amplitude g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3) =
        1 - 12 * (1 - Real.cos s) / 36 ∧
      (3623/4320 : ℝ) + 1/1440 ≤ amplitude g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3)) := by
  simpa only [fidelity_eq_physical] using shared_ball_endpoint

end JointControlRobustnessComplexityConsumer

#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.traceAmplitude_eq_cosineAverage
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.second_moment
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.fourth_moment
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.exact_gap
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.graph_gap_four
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.star_unsafe
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.path_safe
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.axis_formula
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.signed_rows_evaluate
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.drive_hermitian
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.drive_norm
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.strengthened_gap
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.graph_promise_gap
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.inverse_cubic_margin
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.rational_ball_check
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.shared_dyadic_rounding
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.precision_from_input_bits
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.guarded_dot_product
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.scaling_squaring_error
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.left_product_error
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.dyadic_acceptance
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.bit_bounded_acceptance
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.promise_membership
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.promise_hardness
#print axioms JointControlRobustnessComplexityConsumer.shared_ball_endpoint
#print axioms JointControlRobustnessComplexityConsumer.diagonal_endpoint
#print axioms JointControlRobustnessComplexityConsumer.integer_ball_endpoint
#print axioms JointControlRobustnessComplexityConsumer.linear_precision_endpoint
#print axioms JointControlRobustnessComplexityConsumer.certificate_endpoint
#print axioms JointControlRobustnessComplexityConsumer.reduction_endpoint
#print axioms JointControlRobustnessComplexityConsumer.membership_endpoint
#print axioms QuantumInformationStructures.JointControlRobustnessComplexity.fidelity_eq_physical
#print axioms JointControlRobustnessComplexityConsumer.physical_endpoint
#print axioms JointControlRobustnessComplexityConsumer.bit_bounded_endpoint

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumInformationStructures.JointControlRobustnessComplexity
  let consumerRoot := `JointControlRobustnessComplexityConsumer
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    unless source.any (proofRoot.isPrefixOf ·) || consumerRoot.isPrefixOf name do continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"SORRY_FREE_OK declarations={checked}"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
