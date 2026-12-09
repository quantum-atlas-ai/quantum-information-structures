module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.MixedStateMeasurement
public import QuantumInformationStructures.Concepts.QecReproduction.NaimarkDilation
public import QuantumInformationStructures.Concepts.QecReproduction.QuantumChannelKraus

/-!
# Finite real measurement instruments: post-states and composition

This file adds the elementary finite-dimensional real measurement-instrument
layer:

* `measProb A i ψ` is the Born weight `‖A_i ψ‖²`;
* `postState A i ψ` is the normalized post-measurement vector, with the
  zero-probability convention `postState = 0`;
* `postState_normSq` proves that a nonzero-probability post-state has norm one;
* `measProb_eq_gram` identifies the Born weight with
  `⟨ψ, (A_iᵀ A_i) ψ⟩`;
* `projective_repeat_probability_one` proves that immediately repeating a
  projective measurement gives outcome probability one;
* `instrument_composition` and `instrument_composition_product` show that the
  composite Kraus family `B_j A_i` is again complete, and
  `joint_measProb_factor` factors the joint post-state weight into the first
  measurement weight and the conditional second measurement weight.

The development is finite-dimensional and real.  It does not introduce complex
Hilbert spaces, general CPTP/instrument structure theorems, continuous or
infinite-dimensional measurements, or a full theory of measurement post-states.
The zero-probability post-state is set to the zero vector by convention; it is
not a physical state.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open scoped BigOperators

namespace QecReproduction

namespace MeasurementInstrument

open ProjectiveMeasurementAxioms
open PovmAxioms
open QuantumChannelKraus

noncomputable def measProb {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (i : Fin k) (ψ : Fin n → ℝ) : ℝ :=
  normSq ((A i).mulVec ψ)

noncomputable def postState {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (i : Fin k) (ψ : Fin n → ℝ) :
    Fin n → ℝ :=
  if measProb A i ψ = 0 then 0
  else (1 / Real.sqrt (measProb A i ψ)) • (A i).mulVec ψ

/-- Source contract for `QecReproduction.MeasurementInstrument.normSq_smul` with the stated hypotheses. -/
lemma normSq_smul {n : Nat} (c : ℝ) (v : Fin n → ℝ) :
    normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq qinner
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Source contract for `QecReproduction.MeasurementInstrument.postState_zero` with the stated hypotheses. -/
lemma postState_zero {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (i : Fin k) (ψ : Fin n → ℝ)
    (h : measProb A i ψ = 0) :
    postState A i ψ = 0 := by
  simp [postState, h]

/-- Source contract for `QecReproduction.MeasurementInstrument.postState_normSq` with the stated hypotheses. -/
lemma postState_normSq {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (i : Fin k) (ψ : Fin n → ℝ)
    (hp : 0 < measProb A i ψ) :
    normSq (postState A i ψ) = 1 := by
  unfold postState
  rw [ite_eq_right (ne_of_gt hp), normSq_smul]
  have hspos : 0 < Real.sqrt (measProb A i ψ) := Real.sqrt_pos.2 hp
  have hsq : (1 / Real.sqrt (measProb A i ψ)) ^ 2 = 1 / measProb A i ψ := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hp)]
  rw [hsq, one_div, show normSq ((A i).mulVec ψ) = measProb A i ψ by rfl,
    inv_mul_cancel₀ (ne_of_gt hp)]

/-- Source contract for `QecReproduction.MeasurementInstrument.measProb_eq_gram` with the stated hypotheses. -/
lemma measProb_eq_gram {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (i : Fin k) (ψ : Fin n → ℝ) :
    measProb A i ψ = qinner ψ (((A i).transpose * (A i)).mulVec ψ) := by
  unfold measProb
  rw [show normSq ((A i).mulVec ψ) =
      ∑ j, ((A i).mulVec ψ j) ^ 2 by
    simp [normSq, qinner, pow_two]]
  exact NaimarkDilation.gram_identity (A i) ψ

end MeasurementInstrument

end QecReproduction

namespace QecReproduction
namespace MeasurementInstrument
open ProjectiveMeasurementAxioms

/-- Source contract for `QecReproduction.MeasurementInstrument.projective_repeat_probability_one` with the stated hypotheses. -/
theorem projective_repeat_probability_one {n : Nat}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hEsym : E.transpose = E) (hEidem : E * E = E)
    (ψ : Fin n → ℝ) (_hψ : normSq ψ = 1)
    (hp : 0 < qinner ψ (E.mulVec ψ)) :
    let post := (1 / Real.sqrt (qinner ψ (E.mulVec ψ))) • E.mulVec ψ
    qinner post (E.mulVec post) = 1 := by
  dsimp only
  let p := qinner ψ (E.mulVec ψ)
  let v := E.mulVec ψ
  have hvn : normSq v = p := by
    simpa [v, p] using (qinner_project_eq_normSq E hEsym hEidem ψ).symm
  have hfix : E.mulVec v = v := by
    simpa [v] using projective_repeat_deterministic E hEidem ψ
  have hpost : E.mulVec ((1 / Real.sqrt p) • v) =
      (1 / Real.sqrt p) • v := by
    rw [Matrix.mulVec_smul, hfix]
  rw [hpost]
  change normSq ((1 / Real.sqrt p) • v) = 1
  rw [normSq_smul, hvn]
  have hsq : (1 / Real.sqrt p) ^ 2 = 1 / p := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hp)]
  calc
    (1 / Real.sqrt p) ^ 2 * p = (1 / p) * p := by rw [hsq]
    _ = 1 := by rw [one_div, inv_mul_cancel₀ (ne_of_gt hp)]

end MeasurementInstrument
end QecReproduction

namespace QecReproduction
namespace MeasurementInstrument
open QuantumChannelKraus

/-- Source contract for `QecReproduction.MeasurementInstrument.instrument_composition` with the stated hypotheses. -/
theorem instrument_composition {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    IsKrausSet (comp A B) :=
  isKrausSet_comp A B hA hB

/-- Source contract for `QecReproduction.MeasurementInstrument.instrument_composition_product` with the stated hypotheses. -/
theorem instrument_composition_product {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    (∑ ij : Fin k × Fin l,
      (B ij.2 * A ij.1).transpose * (B ij.2 * A ij.1)) = 1 := by
  have h := isKrausSet_comp A B hA hB
  unfold IsKrausSet comp at h
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun q => (let p := finProdFinEquiv.symm q; B p.2 * A p.1).transpose *
      (let p := finProdFinEquiv.symm q; B p.2 * A p.1))] at h
  simpa using h

end MeasurementInstrument
end QecReproduction

namespace QecReproduction
namespace MeasurementInstrument

open ProjectiveMeasurementAxioms

/-- Source contract for `QecReproduction.MeasurementInstrument.joint_measProb_factor` with the stated hypotheses. -/
lemma joint_measProb_factor {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin k) (j : Fin l) (ψ : Fin n → ℝ)
    (hp : 0 < measProb A i ψ) :
    normSq (((B j) * (A i)).mulVec ψ) =
      measProb A i ψ * measProb B j (postState A i ψ) := by
  have hsp : Real.sqrt (measProb A i ψ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hp)
  have hpost : postState A i ψ =
      (1 / Real.sqrt (measProb A i ψ)) • (A i).mulVec ψ := by
    simp [postState, ne_of_gt hp]
  have hscale : (A i).mulVec ψ =
      Real.sqrt (measProb A i ψ) • postState A i ψ := by
    rw [hpost, smul_smul]
    have hmul : Real.sqrt (measProb A i ψ) *
        (1 / Real.sqrt (measProb A i ψ)) = 1 := by
      rw [mul_one_div, div_self hsp]
    rw [hmul, one_smul]
  rw [← Matrix.mulVec_mulVec, hscale, Matrix.mulVec_smul, normSq_smul,
    Real.sq_sqrt (le_of_lt hp)]
  simp [measProb]

end MeasurementInstrument
end QecReproduction
