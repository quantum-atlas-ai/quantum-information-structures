module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.MixedStateMeasurement
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

/-!
# Density matrix induced by a finite pure-state ensemble

For weights `w k` and pure vectors `ψ k`, the file defines

`ensDensity w ψ = ∑ k, w k • |ψ k⟩⟨ψ k|`.

It proves symmetry, positive semidefiniteness, the trace formula
`tr (ensDensity w ψ) = ∑ k, w k * normSq (ψ k)`, and the Born identity

`tr (ensDensity w ψ * E) = ensembleWeight w ψ E`.

Under the usual normalization hypotheses this gives the matrix-form POVM Born
distribution.  Only ensembles of real finite pure vectors are covered; there is
no spectral decomposition of an arbitrary real symmetric PSD matrix, no
complex Hilbert space, and no continuous ensemble.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open QecReproduction
open Matrix
namespace QecReproduction

namespace DensityMatrixEnsemble

open ProjectiveMeasurementAxioms
open PovmAxioms
open MixedStateMeasurement

def outer {n : Nat} (ψ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ψ i * ψ j)

noncomputable def ensDensity {m n : Nat} (w : Fin m → ℝ)
    (ψ : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k, w k • outer (ψ k)

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.outer_transpose` with the stated hypotheses. -/
lemma outer_transpose {n} (ψ : Fin n → ℝ) : (outer ψ)ᵀ = outer ψ := by
  ext i j
  simp [outer, mul_comm]

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.outer_mulVec` with the stated hypotheses. -/
lemma outer_mulVec {n} (ψ x : Fin n → ℝ) :
    (outer ψ).mulVec x = fun i => ψ i * qinner ψ x := by
  ext i
  simp [outer, Matrix.mulVec, dotProduct, qinner, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.outer_qinner` with the stated hypotheses. -/
lemma outer_qinner {n} (x ψ : Fin n → ℝ) :
    qinner x ((outer ψ).mulVec x) = (qinner ψ x) ^ 2 := by
  calc
    qinner x ((outer ψ).mulVec x)
        = ∑ i, x i * (ψ i * qinner ψ x) := by
      simp [qinner, Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc,
        mul_comm, mul_left_comm]
    _ = (∑ i, x i * ψ i) * qinner ψ x := by
      rw [show (∑ i, x i * (ψ i * qinner ψ x)) =
          ∑ i, (x i * ψ i) * qinner ψ x by
        apply Finset.sum_congr rfl
        intro i _
        ring]
      rw [Finset.sum_mul]
    _ = (qinner ψ x) * qinner ψ x := by
      congr 1
      rw [qinner]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (qinner ψ x) ^ 2 := by ring

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.outer_trace` with the stated hypotheses. -/
lemma outer_trace {n} (ψ : Fin n → ℝ) : (outer ψ).trace = normSq ψ := by
  simp [outer, Matrix.trace, normSq, qinner]

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.outer_trace_mul` with the stated hypotheses. -/
lemma outer_trace_mul {n} (ψ : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) :
    (outer ψ * E).trace = qinner ψ (E.mulVec ψ) := by
  unfold Matrix.trace Matrix.diag qinner Matrix.mulVec dotProduct
  simp only [Matrix.mul_apply, outer, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.ensDensity_transpose` with the stated hypotheses. -/
lemma ensDensity_transpose {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (ensDensity w ψ)ᵀ = ensDensity w ψ := by
  simp [ensDensity, Matrix.transpose_sum, outer_transpose]

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.qinner_smul` with the stated hypotheses. -/
lemma qinner_smul {n} (x v : Fin n → ℝ) (a : ℝ) :
    qinner x (a • v) = a * qinner x v := by
  simp only [qinner, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.ensDensity_psd` with the stated hypotheses. -/
lemma ensDensity_psd {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (hw : ∀ k, 0 ≤ w k) (x : Fin n → ℝ) :
    0 ≤ qinner x ((ensDensity w ψ).mulVec x) := by
  unfold ensDensity
  rw [Matrix.sum_mulVec]
  rw [PovmAxioms.qinner_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.smul_mulVec, qinner_smul, outer_qinner]
  exact mul_nonneg (hw k) (sq_nonneg _)

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.trace_ensDensity` with the stated hypotheses. -/
lemma trace_ensDensity {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (ensDensity w ψ).trace = ∑ k, w k * normSq (ψ k) := by
  unfold ensDensity
  calc
    (∑ k, w k • outer (ψ k)).trace = ∑ k, (w k • outer (ψ k)).trace := by
      simpa using Matrix.trace_sum Finset.univ (fun k => w k • outer (ψ k))
    _ = ∑ k, w k * normSq (ψ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_smul, outer_trace]
      rfl

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.trace_ensDensity_mul` with the stated hypotheses. -/
lemma trace_ensDensity_mul {m n} (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (ensDensity w ψ * E).trace = ensembleWeight w ψ E := by
  unfold ensDensity ensembleWeight
  rw [show (∑ k, w k • outer (ψ k)) * E =
      ∑ k, (w k • outer (ψ k)) * E by
    simpa using Matrix.sum_mul Finset.univ (fun k => w k • outer (ψ k)) E]
  rw [show (∑ k, (w k • outer (ψ k)) * E).trace =
      ∑ k, ((w k • outer (ψ k)) * E).trace by
    simpa using Matrix.trace_sum Finset.univ
      (fun k => (w k • outer (ψ k)) * E)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul, Matrix.trace_smul, outer_trace_mul]
  rfl

/-- Source contract for `QecReproduction.DensityMatrixEnsemble.density_born_distribution` with the stated hypotheses. -/
theorem density_born_distribution {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hPSD : ∀ i, IsPSD (E i))
    (hEsum : (∑ i, E i) = 1) :
    (∀ i, 0 ≤ (ensDensity w ψ * E i).trace) ∧
      (∑ i, (ensDensity w ψ * E i).trace) = 1 := by
  constructor
  · intro i
    rw [trace_ensDensity_mul]
    exact ensembleWeight_nonneg w ψ (E i) hw0 (hPSD i)
  · calc
      (∑ i, (ensDensity w ψ * E i).trace) = ∑ i, ensembleWeight w ψ (E i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [trace_ensDensity_mul]
      _ = 1 := ensembleWeight_completeness w ψ E hw1 hψ hEsum

end DensityMatrixEnsemble

end QecReproduction
