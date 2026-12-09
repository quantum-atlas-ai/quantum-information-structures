module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

/-!
# Mixed-state measurement via finite pure-state ensembles

A mixed state is represented by a finite ensemble of pure vectors `ψ k` with
nonnegative weights `w k` summing to one.  For a POVM element `E`, the Born
weight is

`ensembleWeight w ψ E = ∑ k, w k * ⟨ψ k, E ψ k⟩`.

This file proves nonnegativity, the pure-state specialization, and (assuming
each `ψ k` is normalized) completeness of the ensemble Born distribution.  The
normalization hypothesis on the pure vectors is necessary: a density matrix
`∑ w k |ψ k⟩⟨ψ k|` has trace one only when the pure states are normalized.

The representation avoids matrix square roots and spectral theory.  It does not
introduce density matrices, reduced density matrices, entanglement, complex
Hilbert spaces, or continuous ensembles, and it is not a complete
quantum-mechanical axiom system.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace MixedStateMeasurement

open ProjectiveMeasurementAxioms
open PovmAxioms

/-- Born weight of a POVM element on a finite pure-state ensemble. -/
noncomputable def ensembleWeight {m n : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k, w k * qinner (ψ k) (E.mulVec (ψ k))

/-- Source contract for `QecReproduction.MixedStateMeasurement.ensembleWeight_nonneg` with the stated hypotheses. -/
lemma ensembleWeight_nonneg {m n : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hw : ∀ k, 0 ≤ w k) (hE : IsPSD E) :
    0 ≤ ensembleWeight w ψ E := by
  unfold ensembleWeight
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hE (ψ k)))

/-- Source contract for `QecReproduction.MixedStateMeasurement.ensembleWeight_single` with the stated hypotheses. -/
lemma ensembleWeight_single {n : Nat}
    (ψ : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) :
    ensembleWeight (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => ψ) E = qinner ψ (E.mulVec ψ) := by
  simp [ensembleWeight]

/-- Source contract for `QecReproduction.MixedStateMeasurement.ensembleWeight_completeness` with the stated hypotheses. -/
lemma ensembleWeight_completeness {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hEsum : (∑ i, E i) = 1) :
    (∑ i, ensembleWeight w ψ (E i)) = 1 := by
  calc
    (∑ i, ensembleWeight w ψ (E i))
        = ∑ i, ∑ k, w k * qinner (ψ k) ((E i).mulVec (ψ k)) := by
      rfl
    _ = ∑ k, ∑ i, w k * qinner (ψ k) ((E i).mulVec (ψ k)) := by
      rw [Finset.sum_comm]
    _ = ∑ k, w k * ∑ i, qinner (ψ k) ((E i).mulVec (ψ k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    _ = ∑ k, w k * qinner (ψ k) (ψ k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← PovmAxioms.povm_completeness E hEsum (ψ k)]
    _ = ∑ k, w k * normSq (ψ k) := by
      rfl
    _ = ∑ k, w k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hψ k]
      ring
    _ = 1 := hw

/-- Source contract for `QecReproduction.MixedStateMeasurement.ensemble_born_distribution` with the stated hypotheses. -/
theorem ensemble_born_distribution {m n k : Nat}
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ)
    (E : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hψ : ∀ k, normSq (ψ k) = 1)
    (hPSD : ∀ i, IsPSD (E i))
    (hEsum : (∑ i, E i) = 1) :
    (∀ i, 0 ≤ ensembleWeight w ψ (E i)) ∧
      (∑ i, ensembleWeight w ψ (E i)) = 1 := by
  exact ⟨fun i => ensembleWeight_nonneg w ψ (E i) hw0 (hPSD i),
    ensembleWeight_completeness w ψ E hw1 hψ hEsum⟩

end MixedStateMeasurement

end QecReproduction
