import QuantumInformationStructures.NptWerner8.Bell
import QuantumInformationStructures.NptWerner8.Crossed
import QuantumInformationStructures.NptWerner8.KernelCheck
import QuantumInformationStructures.NptWerner8.Representative
import QuantumInformationStructures.NptWerner8.StateChoi
import Lean.Util.CollectAxioms

/-! Strict consumers for the explicit state and the conditional matrix and scalar steps. -/

set_option autoImplicit false

open scoped ComplexOrder
open NptWerner8

namespace NptWerner8Consumer

/-- Consume the precise normalized Bell-fidelity inequality. -/
theorem checked_scalar_bound (s c : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : 2 * c ≤ Real.sqrt (s * (1 - s))) :
    (s + 2 * c) / 2 ≤ (1 + Real.sqrt 2) / 4 :=
  bell_bound s c hs hs' hc

/-- Consume the power estimate for the four normalized output populations. -/
theorem checked_power_bound (a b c d x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : a + b + c + d = 1) (hx : x ≤ Real.sqrt (a*d))
    (h : ∀ t : ℕ,
      x ^ (t+1) ≤ 2 * Real.sqrt (Real.sqrt (a*d) * Real.sqrt (b*c)) ^ (t+1) +
        2 * Real.sqrt (b*c) ^ (t+1)) :
    ((a+d) + 2*x) / 2 ≤ (1 + Real.sqrt 2) / 4 :=
  fidelity_of_power_estimates a b c d x ha hb hc hd ht hx h

/-- Independently bind the universal number of tensor copies. -/
theorem checked_tensor_positivity {I O : Type} [Fintype I] [Fintype O]
    (A B : Matrix (I × O) (I × O) ℂ)
    (hp : Matrix.PosSemidef (A+B)) (hm : Matrix.PosSemidef (A-B))
    (ht : Matrix.PosSemidef (inputPT B)) :
    ∀ n : ℕ, Matrix.PosSemidef (choiPower A n + choiPower B n) ∧
      Matrix.PosSemidef (choiPower A n - choiPower B n) ∧
      Matrix.PosSemidef (inputPT (choiPower B n)) :=
  power_psd A B hp hm ht

/-- Independently bind the coefficient matrix's zero off-phase entries. -/
theorem checked_phase_support (r c : Fin 4 → Fin 8)
    (h : phase 1 r ≠ phase 1 c) :
    (scaledJ - scaledQ 1) r c = 0 :=
  entries_support 1 r c h

/-- Pin the signed Appendix A coefficients in their full lexicographic order. -/
theorem checked_coefficient_order : List.ofFn coefficient =
    ([88, 77, 16, 24, 24, 16, 380, 40, -288, 128, -525, 760, -288, -525,
      884, -876, 612, -756, 128, 760, -876, 2060, -756, -172] : List ℤ) := by
  decide +kernel

/-- Consume the explicit positive trace-one state and its nonzero NPT witness. -/
theorem checked_npt :
    let F : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
      Equiv.Perm.permMatrix ℂ (Equiv.prodComm (Fin 8) (Fin 8))
    let R := (1 / 1448 : ℝ) • ((23 : ℝ) • (1 : Matrix _ _ ℂ) - (3 : ℝ) • F)
    let u : Fin 8 × Fin 8 → ℂ := fun i => if i.1 = i.2 then 1 else 0
    let RΓ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ := fun i j =>
      R (i.1, j.2) (j.1, i.2)
    R.PosDef ∧ R.trace = 1 ∧ u ≠ 0 ∧ RΓ.mulVec u = (-1 / 1448 : ℂ) • u :=
  ⟨rho_posDef, rho_trace, diagonalVector_nonzero, rho_negative_eigen⟩

/-- Consume the exact contractions of the three candidate kernel columns of the representatives. -/
theorem checked_kernel_columns :
    (∀ i : Fin 22, contractionEntry (referenceWord 1 3 i) 0 0 = 0) ∧
    (∀ i : Fin 42, contractionEntry (referenceWord 1 4 i) 0 1 = 0) ∧
    (∀ i : Fin 42, contractionEntry (referenceWord 1 4 i) 1 0 = 0) :=
  checked_contraction

/-- Bind each exact rational factor to the actual coefficient entry it reconstructs. -/
theorem checked_ldl_entry (k : Fin 4) (j : Fin 5) (r c : Fin (blockSize j)) :
    (entries k (referenceWord (positiveAxis k) j r)
      (referenceWord (positiveAxis k) j c) : ℚ) =
        ∑ a, upper k j a r * pivot k j a * upper k j a c := by
  simpa only [mul_assoc] using gram_entry k j r c

/-- Consume positivity of the exact complex blocks and definiteness after kernel correction. -/
theorem checked_representatives :
    (∀ k j, Matrix.PosSemidef (block k j)) ∧ (∀ j, Matrix.PosDef (block 3 j)) :=
  ⟨block_psd, corrected_block_pd⟩

/-- Consume the actual physical Choi output for every number of copies. -/
theorem checked_density_power (n : ℕ) :
    applyChoi (choiPower J n) (vectorPower diagonalVector n) (vectorPower diagonalVector n) =
      ((2143040 : ℂ) ^ n) • densityPower n :=
  choi_state_power n

/-- The fixed-input equality is required at one copy and propagates to every tensor power. -/
theorem checked_contraction_power {I O : Type} [Fintype I]
    (A B : Matrix (I × O) (I × O) ℂ) (u : I → ℂ)
    (h : contract A u = contract B u) (n : ℕ) :
    contract (choiPower A n) (vectorPower u n) =
      contract (choiPower B n) (vectorPower u n) :=
  contract_power_eq A B u h n

/-- Verify the crossed-block statement with its kernel condition visible to the caller. -/
theorem checked_crossed {I O : Type} [Fintype I] [Fintype O]
    (A B : Matrix (I × O) (I × O) ℂ) (h₁ : Matrix.PosSemidef (A - B))
    (h₂ : Matrix.PosSemidef (inputPT B)) (u : I → ℂ) (z : Bool → I → ℂ)
    (hz : z false + z true = u) (hk : contract (A - B) (star u) = 0) :
    Matrix.PosSemidef (crossedBlocks A z) :=
  crossed_psd A B h₁ h₂ u z hz hk

end NptWerner8Consumer

#print axioms NptWerner8Consumer.checked_scalar_bound
#print axioms NptWerner8Consumer.checked_power_bound
#print axioms NptWerner8Consumer.checked_tensor_positivity
#print axioms NptWerner8Consumer.checked_phase_support
#print axioms NptWerner8Consumer.checked_coefficient_order
#print axioms NptWerner8Consumer.checked_npt
#print axioms NptWerner8Consumer.checked_kernel_columns
#print axioms NptWerner8Consumer.checked_ldl_entry
#print axioms NptWerner8Consumer.checked_representatives
#print axioms NptWerner8Consumer.checked_density_power
#print axioms NptWerner8Consumer.checked_contraction_power
#print axioms NptWerner8Consumer.checked_crossed
#print axioms NptWerner8.pivot_nonneg
#print axioms NptWerner8.pivot_pos
#print axioms NptWerner8.tensor_power_bound
#print axioms NptWerner8.recurrence_improves

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumInformationStructures.NptWerner8
  let consumerRoot := `NptWerner8Consumer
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
