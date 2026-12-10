/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Foundations.PureStateMath.MixedState
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath
open Qatlib

set_option autoImplicit false
noncomputable section
namespace QuantumInformationStructures.MagicDistill.Triorthogonal
open scoped BigOperators ComplexOrder

def stateOverlap {D : ℕ} (ψ : Fin D → ℂ) (ρ : Matrix (Fin D) (Fin D) ℂ) : ℂ :=
  dotProduct (fun i => starRingEnd ℂ (ψ i)) (ρ.mulVec ψ)

def magicStateError {D : ℕ} (ψ : Fin D → ℂ) (ρ : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  1 - (stateOverlap ψ ρ).re

def GateTeleportationConsumption : Prop :=
  ∀ (D : ℕ) (anc outIdeal : Fin D → ℂ) (ρ : Operator D) (pIn : ℝ),
    0 ≤ pIn → pIn ≤ 1 →
    IsDensityOperator ρ →
    magicStateError anc ρ ≤ pIn →
      magicStateError outIdeal ρ ≤ pIn

/-- Refutes the draft `GateTeleportationConsumption` contract. -/
theorem not_gateTeleportationConsumption : ¬ GateTeleportationConsumption := by
  intro h
  have hρ : IsDensityOperator (1 : Operator 1) := ⟨Matrix.PosSemidef.one, by simp⟩
  have hf := h 1 (fun _ => 1) (fun _ => 0) 1 0 (by norm_num) (by norm_num) hρ
    (by norm_num [magicStateError, stateOverlap, Matrix.mulVec, dotProduct])
  norm_num [magicStateError, stateOverlap, Matrix.mulVec, dotProduct] at hf

structure AGCodeParams where
  g : ℕ
  n' : ℕ
  a : ℕ
  k : ℕ
  N : ℕ
  n : ℕ
  d : ℕ
  t : ℕ
  h_places : n' - 4 + g ≥ 7 * (3 * g + 2)
  h_a : a ≥ 3 * g + 2
  h_a_cap : n' - 4 + g - 7 * a ≥ 0
  h_k : a - 3 * g - 1 ≥ k ∧ 0 < k
  h_N : n' - 2 ≥ N ∧ N ≥ n' - 2 - g
  h_n : n = N - k
  h_d : d ≥ a - k - (2 * g - 2)
  h_t : 0 < t ∧ (t : ℕ) ≤ (a - k - (2 * g - 2) - g - 1) / 2

def AGFamilyAsymptoticGood (seq : ℕ → AGCodeParams) : Prop :=
  (∃ cK > 0, ∀ᶠ i in Filter.atTop, cK * (seq i).n ≤ ((seq i).k : ℝ)) ∧
  (∃ cD > 0, ∀ᶠ i in Filter.atTop, cD * (seq i).n ≤ ((seq i).d : ℝ)) ∧
  (∃ cT > 0, ∀ᶠ i in Filter.atTop, cT * (seq i).n ≤ ((seq i).t : ℝ))

def AGCodeAsymptoticParameters : Prop :=
  ∀ (seq : ℕ → AGCodeParams) (cR : ℝ),
    1 < cR →
    (∀ᶠ i in Filter.atTop, (seq i).n' ≥ (cR * ((seq i).g + 1))) →
    AGFamilyAsymptoticGood seq

def agThinFamily (i : ℕ) : AGCodeParams where
  g := 0
  n' := i + 100
  a := 4
  k := 1
  N := i + 98
  n := i + 97
  d := 3
  t := 1
  h_places := by omega
  h_a := by norm_num
  h_a_cap := Nat.zero_le _
  h_k := by norm_num
  h_N := by constructor <;> omega
  h_n := by omega
  h_d := by norm_num
  h_t := by norm_num

/-- Refutes the draft `AGCodeAsymptoticParameters` contract. -/
theorem not_agCodeAsymptoticParameters : ¬ AGCodeAsymptoticParameters := by
  intro h
  have hgood := h agThinFamily 2 (by norm_num) (Filter.Eventually.of_forall (by
    intro i
    simp only [agThinFamily]
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    norm_num
    linarith))
  obtain ⟨cK, hcK, hevent⟩ := hgood.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / cK)
  have hbound := hN (N + j) (by omega)
  simp only [agThinFamily, Nat.cast_add, Nat.cast_ofNat] at hbound
  norm_num only [Nat.cast_one] at hbound
  have hmul : 1 < (j : ℝ) * cK := (div_lt_iff₀ hcK).mp hj
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [mul_nonneg hcK.le hN0]

end QuantumInformationStructures.MagicDistill.Triorthogonal
