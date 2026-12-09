module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.FiniteProbability
public import QuantumInformationStructures.QecReproduction.RepetitionThresholdInequality
public import QuantumInformationStructures.QecReproduction.MeasurementFailureBound

/-!
# Finite joint data/measurement failure probability

The data patterns are `Fin 3 → Bool`; the measurement patterns are represented
as `(Fin 3 → Bool) × (Fin 3 → Bool)` (the curried form of the two syndrome
bits, each measured three times).  Product weights are independent Bernoulli
weights.

`dataFail` contains the four weight-≥2 data patterns.  `bitSuccess` contains
the four bit-patterns with at most one measurement error; `measFail` is the
complement of `bitSuccess × bitSuccess`.  `jointFail` is the union of data
failure and measurement failure.

The main result is the probability bound

`P(jointFail) ≤ P3 p + measureFail2 r`,

with `P(dataFail)=P3 p` and `P(measFail)=measureFail2 r`.  A second theorem
combines this with the finite threshold inequality to get `< p`.

This is a finite independent Bernoulli model.  It is not measure-theoretic
probability and not a fault-tolerant circuit or threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
open scoped BigOperators
open QecReproduction
namespace QecReproduction

namespace FailureProbabilityInstance

open FiniteProbability
open RepetitionThreshold
open MeasurementFailureBound

abbrev DataPattern := Fin 3 → Bool
abbrev BitPattern := Fin 3 → Bool
abbrev MeasPattern := BitPattern × BitPattern

def pat3 (a b c : Bool) : Fin 3 → Bool := ![a,b,c]

def dataWeight (p : ℝ) (d : DataPattern) : ℝ :=
  ∏ i, (if d i then p else 1 - p)

def bitWeight (r : ℝ) (b : BitPattern) : ℝ :=
  ∏ i, (if b i then r else 1 - r)

def measWeight (r : ℝ) (m : MeasPattern) : ℝ :=
  prodWeight (bitWeight r) (bitWeight r) m

def dataFail : Finset DataPattern :=
  {pat3 true true false, pat3 true false true, pat3 false true true, pat3 true true true}

def bitSuccess : Finset BitPattern :=
  {pat3 false false false, pat3 true false false, pat3 false true false, pat3 false false true}

def measFail : Finset MeasPattern :=
  (Finset.univ : Finset MeasPattern) \ (bitSuccess ×ˢ bitSuccess)

/-- Source contract for `QecReproduction.FailureProbabilityInstance.dataWeight_pat` with the stated hypotheses. -/
@[simp] lemma dataWeight_pat (p : ℝ) (a b c : Bool) :
    dataWeight p (pat3 a b c) = (if a then p else 1-p) * (if b then p else 1-p) * (if c then p else 1-p) := by
  rcases a <;> rcases b <;> rcases c <;>
    simp [dataWeight, pat3, Fin.prod_univ_three]

/-- Source contract for `QecReproduction.FailureProbabilityInstance.bitWeight_pat` with the stated hypotheses. -/
@[simp] lemma bitWeight_pat (r : ℝ) (a b c : Bool) :
    bitWeight r (pat3 a b c) = (if a then r else 1-r) * (if b then r else 1-r) * (if c then r else 1-r) := by
  rcases a <;> rcases b <;> rcases c <;>
    simp [bitWeight, pat3, Fin.prod_univ_three]


/-- Source contract for `QecReproduction.FailureProbabilityInstance.sum_bool_weight` with the stated hypotheses. -/
lemma sum_bool_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    (∑ b : ι → Bool, ∏ i, (if b i then r else 1 - r)) = 1 := by
  have h := (Finset.prod_univ_sum
    (t := fun _ : ι => (Finset.univ : Finset Bool))
    (f := fun _ b => if b then r else 1 - r)).symm
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_bool] using h

/-- Source contract for `QecReproduction.FailureProbabilityInstance.dataWeight_isWeight` with the stated hypotheses. -/
lemma dataWeight_isWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    isWeight (dataWeight p) := by
  constructor
  · intro d
    exact Finset.prod_nonneg (fun i _ => by
      by_cases h : d i <;> simp [h, hp0, sub_nonneg.mpr hp1])
  · simpa [dataWeight] using sum_bool_weight (ι := Fin 3) p

/-- Source contract for `QecReproduction.FailureProbabilityInstance.bitWeight_isWeight` with the stated hypotheses. -/
lemma bitWeight_isWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    isWeight (bitWeight r) := by
  constructor
  · intro b
    exact Finset.prod_nonneg (fun i _ => by
      by_cases h : b i <;> simp [h, hr0, sub_nonneg.mpr hr1])
  · simpa [bitWeight] using sum_bool_weight (ι := Fin 3) r

/-- Source contract for `QecReproduction.FailureProbabilityInstance.measWeight_isWeight` with the stated hypotheses. -/
lemma measWeight_isWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    isWeight (measWeight r) := by
  have heq : measWeight r = prodWeight (bitWeight r) (bitWeight r) := by
    funext m
    rfl
  rw [heq]
  exact isWeight_prod (bitWeight_isWeight hr0 hr1) (bitWeight_isWeight hr0 hr1)

/-- Source contract for `QecReproduction.FailureProbabilityInstance.data_fail_prob` with the stated hypotheses. -/
lemma data_fail_prob (p : ℝ) :
    probOf (dataWeight p) dataFail = P3 p := by
  simp only [dataFail, probOf]
  repeat rw [Finset.sum_insert (by decide)]
  simp [dataWeight_pat, P3]
  ring

/-- Source contract for `QecReproduction.FailureProbabilityInstance.bit_success_prob` with the stated hypotheses. -/
lemma bit_success_prob (r : ℝ) :
    probOf (bitWeight r) bitSuccess = 1 - measureFail1 r := by
  simp only [bitSuccess, probOf]
  repeat rw [Finset.sum_insert (by decide)]
  simp [bitWeight_pat, measureFail1]
  ring

/-- Source contract for `QecReproduction.FailureProbabilityInstance.meas_success_prob` with the stated hypotheses. -/
lemma meas_success_prob (r : ℝ) :
    probOf (measWeight r) (bitSuccess ×ˢ bitSuccess) =
      (1 - measureFail1 r) * (1 - measureFail1 r) := by
  rw [show measWeight r = prodWeight (bitWeight r) (bitWeight r) by rfl]
  rw [probOf_prod]
  rw [bit_success_prob]

/-- Source contract for `QecReproduction.FailureProbabilityInstance.meas_fail_prob` with the stated hypotheses. -/
lemma meas_fail_prob {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    probOf (measWeight r) measFail = measureFail2 r := by
  unfold measFail
  rw [probOf_compl (measWeight_isWeight hr0 hr1)]
  rw [meas_success_prob]
  unfold measureFail2
  ring

def jointFail : Finset (DataPattern × MeasPattern) :=
  (dataFail ×ˢ (Finset.univ : Finset MeasPattern)) ∪
    ((Finset.univ : Finset DataPattern) ×ˢ measFail)

/-- Source contract for `QecReproduction.FailureProbabilityInstance.joint_fail_prob_le` with the stated hypotheses. -/
theorem joint_fail_prob_le {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    probOf (prodWeight (dataWeight p) (measWeight r)) jointFail
      ≤ P3 p + measureFail2 r := by
  have hw : isWeight (prodWeight (dataWeight p) (measWeight r)) :=
    isWeight_prod (dataWeight_isWeight hp0 hp1) (measWeight_isWeight hr0 hr1)
  calc
    probOf (prodWeight (dataWeight p) (measWeight r)) jointFail
        ≤ probOf (prodWeight (dataWeight p) (measWeight r))
            (dataFail ×ˢ (Finset.univ : Finset MeasPattern)) +
          probOf (prodWeight (dataWeight p) (measWeight r))
            ((Finset.univ : Finset DataPattern) ×ˢ measFail) := by
      apply probOf_union_le_add hw
    _ = P3 p * 1 + 1 * measureFail2 r := by
      rw [probOf_prod, probOf_prod]
      rw [data_fail_prob, probOf_univ (measWeight_isWeight hr0 hr1)]
      rw [probOf_univ (dataWeight_isWeight hp0 hp1), meas_fail_prob hr0 hr1]
    _ = P3 p + measureFail2 r := by ring

/-- Probability version of the measurement-noise threshold region. -/
theorem measured_noise_threshold_probability {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hth : P3 p + 6 * r ^ 2 < p) :
    probOf (prodWeight (dataWeight p) (measWeight r)) jointFail < p := by
  have hp1' : p ≤ 1 := by linarith
  have hle := joint_fail_prob_le (le_of_lt hp0) hp1' hr0 hr1
  have hq := measureFail2_le r hr0 hr1
  nlinarith

end FailureProbabilityInstance

end QecReproduction
