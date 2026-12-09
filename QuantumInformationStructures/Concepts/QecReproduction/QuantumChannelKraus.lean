module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

/-!
# Finite real Kraus channels: trace preservation and composition

A finite Kraus set `A : Fin k → Matrix (Fin n) (Fin n) ℝ` satisfies
`∑ i, A_iᵀ A_i = 1`.  The associated linear map on matrices is
`channelMap A ρ = ∑ i, A_i ρ A_iᵀ`.  This file proves:

* `trace_channelMap`: `trace (channelMap A ρ) = trace ρ` for every matrix `ρ`;
* `isKrausSet_comp`: the composite family `B_j A_i` is again a Kraus set when
  `A` and `B` are.

The composite order `B_j A_i` is the one compatible with the convention
`∑ Cᵀ C = 1`: it represents applying channel `A` first and channel `B` second.
Using the opposite order `A_i B_j` would require the other completeness
convention `∑ C Cᵀ = 1`; the naive `A_i B_j` is not closed under the stated
`IsKrausSet` condition.

This is only the finite-dimensional real matrix version.  Complete positivity,
Stinespring dilation, CPTP theory, infinite dimensions and physical
interpretation are not formalized here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace QecReproduction

namespace QuantumChannelKraus

/-- A finite real Kraus set: `∑ i, A_iᵀ A_i = 1`. -/
def IsKrausSet {n k : Nat} (A : Fin k → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∑ i, (A i).transpose * (A i)) = 1

/-- Quantum channel in Kraus form. -/
noncomputable def channelMap {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, A i * ρ * (A i).transpose

/-- Source contract for `QecReproduction.QuantumChannelKraus.trace_conj` with the stated hypotheses. -/
lemma trace_conj {n : Nat} (A ρ : Matrix (Fin n) (Fin n) ℝ) :
    (A * ρ * A.transpose).trace = (ρ * (A.transpose * A)).trace := by
  calc
    (A * ρ * A.transpose).trace = (A.transpose * A * ρ).trace := by
      simpa [Matrix.mul_assoc] using Matrix.trace_mul_cycle A ρ A.transpose
    _ = (ρ * (A.transpose * A)).trace := by
      exact Matrix.trace_mul_comm (A.transpose * A) ρ

/-- Source contract for `QecReproduction.QuantumChannelKraus.trace_channelMap` with the stated hypotheses. -/
lemma trace_channelMap {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    (channelMap A ρ).trace = ρ.trace := by
  unfold channelMap
  rw [Matrix.trace_sum]
  simp_rw [trace_conj]
  rw [← Matrix.trace_sum]
  rw [← Matrix.mul_sum]
  rw [hA, Matrix.mul_one]

/-- Composite Kraus set: first apply `A`, then `B`.  The order `B_j * A_i` is
the one compatible with the convention `∑ Cᵀ C = 1`. -/
def comp {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ) :
    Fin (k * l) → Matrix (Fin n) (Fin n) ℝ :=
  fun q =>
    let p := finProdFinEquiv.symm q
    B p.2 * A p.1

/-- Source contract for `QecReproduction.QuantumChannelKraus.isKrausSet_comp` with the stated hypotheses. -/
lemma isKrausSet_comp {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    IsKrausSet (comp A B) := by
  unfold IsKrausSet comp
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun q => (let p := finProdFinEquiv.symm q; B p.2 * A p.1).transpose *
      (let p := finProdFinEquiv.symm q; B p.2 * A p.1))]
  simp only [Equiv.symm_apply_apply, Matrix.transpose_mul]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Eq.trans ?_ hA
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, (A i).transpose * (B j).transpose * (B j * A i))
        = (A i).transpose * (∑ j, (B j).transpose * B j) * A i := by
      simp [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    _ = (A i).transpose * 1 * A i := by rw [hB]
    _ = (A i).transpose * A i := by rw [Matrix.mul_one]

end QuantumChannelKraus

end QecReproduction
