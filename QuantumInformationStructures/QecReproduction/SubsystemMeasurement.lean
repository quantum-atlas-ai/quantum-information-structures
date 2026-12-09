module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

/-!
# Subsystem measurement on finite real product states

For product vectors `ψ : Fin n → ℝ` and `φ : Fin m → ℝ`, this file defines
`prodVec ψ φ : Fin n × Fin m → ℝ` and the subsystem POVM weight

`subsystemWeight A ψ φ i =
  ⟨ψ, (A i)ᵀ (A i) ψ⟩ * ‖φ‖²`

for given Kraus factors `A` with `∑ i, (A i)ᵀ (A i) = 1`.  It proves:

* the product squared norm factors as `‖ψ ⊗ φ‖² = ‖ψ‖² ‖φ‖²`;
* each subsystem weight is nonnegative;
* the weights sum to `‖ψ‖² ‖φ‖²`;
* when both factors are normalized, the weights form a probability
  distribution;
* when `φ` is normalized, the individual outcome weights are independent of
  `φ` and equal the `A`-POVM weights on `ψ`.

The product squared norm on `Fin n × Fin m` is written with `prodNormSq`,
because the existing `qinner`/`normSq` API is indexed by a single `Fin` type.

This is only a finite-dimensional real product-state model.  It has no
entanglement or reduced density matrices, no post-measurement states, no
continuous POVMs, and no full quantum-mechanical axiom system.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace QecReproduction

namespace SubsystemMeasurement

open ProjectiveMeasurementAxioms

/-- Product vector on the bipartite index `Fin n × Fin m`. -/
def prodVec {n m : Nat} (ψ : Fin n → ℝ) (φ : Fin m → ℝ) :
    Fin n × Fin m → ℝ :=
  fun p => ψ p.1 * φ p.2

/-- Squared norm on the product index type; `qinner` itself is `Fin`-indexed,
so the product space uses the same sum-of-squares formula directly. -/
def prodNormSq {n m : Nat} (v : Fin n × Fin m → ℝ) : ℝ :=
  ∑ p, (v p) ^ 2

/-- Source contract for `QecReproduction.SubsystemMeasurement.normSq_prodVec` with the stated hypotheses. -/
lemma normSq_prodVec {n m : Nat} (ψ : Fin n → ℝ) (φ : Fin m → ℝ) :
    prodNormSq (prodVec ψ φ) = normSq ψ * normSq φ := by
  unfold prodNormSq normSq qinner prodVec
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [pow_two]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Subsystem POVM weight for the product state `ψ ⊗ φ`. -/
noncomputable def subsystemWeight {n m k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ℝ) (φ : Fin m → ℝ) (i : Fin k) : ℝ :=
  qinner ψ (((A i).transpose * (A i)).mulVec ψ) * normSq φ

/-- Source contract for `QecReproduction.SubsystemMeasurement.qinner_gram` with the stated hypotheses. -/
lemma qinner_gram {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) :
    qinner ψ ((A.transpose * A).mulVec ψ) = normSq (A.mulVec ψ) := by
  have hdot : ψ ⬝ᵥ ((A.transpose * A).mulVec ψ) =
      (A.mulVec ψ) ⬝ᵥ (A.mulVec ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← Matrix.mulVec_transpose (A := A.transpose)]
    simp
  calc
    qinner ψ ((A.transpose * A).mulVec ψ) =
        ψ ⬝ᵥ ((A.transpose * A).mulVec ψ) := rfl
    _ = (A.mulVec ψ) ⬝ᵥ (A.mulVec ψ) := hdot
    _ = ∑ j, (A.mulVec ψ j) ^ 2 := by
      simp [dotProduct, pow_two]
    _ = normSq (A.mulVec ψ) := by
      simp [normSq, qinner, pow_two]

/-- Source contract for `QecReproduction.SubsystemMeasurement.subsystemWeight_nonneg` with the stated hypotheses. -/
lemma subsystemWeight_nonneg {n m k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ℝ) (φ : Fin m → ℝ) (i : Fin k) :
    0 ≤ subsystemWeight A ψ φ i := by
  unfold subsystemWeight
  have h1 : 0 ≤ qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
    rw [qinner_gram]
    exact normSq_nonneg ((A i).mulVec ψ)
  exact mul_nonneg h1 (normSq_nonneg φ)

/-- Source contract for `QecReproduction.SubsystemMeasurement.subsystemWeight_completeness` with the stated hypotheses. -/
lemma subsystemWeight_completeness {n m k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : (∑ i, (A i).transpose * (A i)) = 1)
    (ψ : Fin n → ℝ) (φ : Fin m → ℝ) :
    (∑ i, subsystemWeight A ψ φ i) = normSq ψ * normSq φ := by
  let E : Fin k → Matrix (Fin n) (Fin n) ℝ := fun i => (A i).transpose * (A i)
  have hE : (∑ i, E i) = 1 := by simpa [E] using hA
  calc
    (∑ i, subsystemWeight A ψ φ i) =
        (∑ i, qinner ψ ((E i).mulVec ψ)) * normSq φ := by
      simp [subsystemWeight, E, Finset.sum_mul]
    _ = qinner ψ ψ * normSq φ := by
      rw [← PovmAxioms.povm_completeness E hE ψ]
    _ = normSq ψ * normSq φ := rfl

/-- Source contract for `QecReproduction.SubsystemMeasurement.subsystemWeight_of_normSq_phi_eq_one` with the stated hypotheses. -/
lemma subsystemWeight_of_normSq_phi_eq_one {n m k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ℝ) (φ : Fin m → ℝ) (i : Fin k)
    (hφ : normSq φ = 1) :
    subsystemWeight A ψ φ i =
      qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
  simp [subsystemWeight, hφ]

/-- Source contract for `QecReproduction.SubsystemMeasurement.subsystem_measurement_distribution` with the stated hypotheses. -/
theorem subsystem_measurement_distribution {n m k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : (∑ i, (A i).transpose * (A i)) = 1)
    (ψ : Fin n → ℝ) (φ : Fin m → ℝ)
    (hψ : normSq ψ = 1) (hφ : normSq φ = 1) :
    (∀ i, 0 ≤ subsystemWeight A ψ φ i) ∧
      (∑ i, subsystemWeight A ψ φ i) = 1 := by
  refine ⟨fun i => subsystemWeight_nonneg A ψ φ i, ?_⟩
  rw [subsystemWeight_completeness A hA ψ φ, hψ, hφ]
  norm_num

end SubsystemMeasurement

end QecReproduction
