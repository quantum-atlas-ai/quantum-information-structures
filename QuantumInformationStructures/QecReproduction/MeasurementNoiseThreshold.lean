module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.RepetitionThresholdInequality
public import QuantumInformationStructures.QecReproduction.MeasurementFailureBound
public import QuantumInformationStructures.QecReproduction.SingleLevelQuantumThreshold

/-!
# Joint data/measurement failure and a measurement-noise threshold region

This file combines two finite toy failure terms:

* data failure `P3 p` (at least two of three data `X` errors);
* measurement failure `measureFail2 r` (at least one of two syndrome bits
  fails its three-measurement majority, each bit with error probability `r`).

They are combined by the independent-product formula

`jointFailProb p r = P3 p + measureFail2 r - P3 p * measureFail2 r`
`                   = 1 - (1 - P3 p) (1 - measureFail2 r)`.

For `0 < p < 1/2` and `0 ≤ r ≤ 1`, the theorem
`joint_fail_below_physical` proves that
`P3 p + 6 r^2 < p` implies `jointFailProb p r < p`, and
`joint_fail_below_physical_of_r_sq` gives the explicit sufficient condition
`r^2 < (p - P3 p) / 6`.

The model is the finite independent data-X / repeated-syndrome-measurement toy
with a perfect decoding table.  The product formula is an explicit modelling
assumption; no measure-theoretic probability space, fault-tolerant circuit,
code family, general decoder, or physical-to-logical map is formalized, so this
is not a quantum threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace MeasurementNoiseThreshold

open RepetitionThreshold
open MeasurementFailureBound

/-- Joint failure probability for independent data and syndrome-measurement
failure events. -/
noncomputable def jointFailProb (p r : ℝ) : ℝ :=
  P3 p + measureFail2 r - P3 p * measureFail2 r

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.jointFailProb_eq` with the stated hypotheses. -/
lemma jointFailProb_eq (p r : ℝ) :
    jointFailProb p r = 1 - (1 - P3 p) * (1 - measureFail2 r) := by
  unfold jointFailProb
  ring

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.P3_nonneg` with the stated hypotheses. -/
lemma P3_nonneg {p : ℝ} (_h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    0 ≤ P3 p := by
  have hp : P3 p = p ^ 2 * (3 - 2 * p) := by
    unfold P3
    ring
  rw [hp]
  exact mul_nonneg (sq_nonneg p) (by linarith)

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.measureFail1_nonneg_local` with the stated hypotheses. -/
lemma measureFail1_nonneg_local {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ measureFail1 r := by
  rw [measureFail1_eq]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hcube : 0 ≤ r ^ 3 := by positivity
  nlinarith

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.measureFail1_le_one_local` with the stated hypotheses. -/
lemma measureFail1_le_one_local {r : ℝ} (h0 : 0 ≤ r) (_h1 : r ≤ 1) :
    measureFail1 r ≤ 1 := by
  rw [measureFail1_eq]
  nlinarith [sq_nonneg (1 - r), mul_nonneg h0 (sq_nonneg (1 - r))]

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.measureFail2_nonneg_local` with the stated hypotheses. -/
lemma measureFail2_nonneg_local {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ measureFail2 r := by
  let q := measureFail1 r
  have hq0 : 0 ≤ q := measureFail1_nonneg_local h0 h1
  have hq1 : q ≤ 1 := measureFail1_le_one_local h0 h1
  have hfac : measureFail2 r = q * (2 - q) := by
    unfold measureFail2
    ring
  rw [hfac]
  exact mul_nonneg hq0 (by linarith)

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.jointFailProb_nonneg` with the stated hypotheses. -/
lemma jointFailProb_nonneg {p r : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ jointFailProb p r := by
  have hP0 : 0 ≤ P3 p := P3_nonneg h0 h1
  have hP1 : P3 p ≤ 1 := by
    have hfac : 1 - P3 p = (1 - p) ^ 2 * (1 + 2 * p) := by
      unfold P3
      ring
    have hnonneg : 0 ≤ (1 - p) ^ 2 * (1 + 2 * p) :=
      mul_nonneg (sq_nonneg (1 - p)) (by linarith)
    linarith
  have hq0 : 0 ≤ measureFail2 r := measureFail2_nonneg_local hr0 hr1
  have hcoef : 0 ≤ 1 - P3 p := by linarith
  have hform : jointFailProb p r = P3 p + measureFail2 r * (1 - P3 p) := by
    unfold jointFailProb
    ring
  rw [hform]
  exact add_nonneg hP0 (mul_nonneg hq0 hcoef)

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.jointFailProb_le_add` with the stated hypotheses. -/
lemma jointFailProb_le_add {p r : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    jointFailProb p r ≤ P3 p + measureFail2 r := by
  have hP0 : 0 ≤ P3 p := P3_nonneg h0 h1
  have hq0 : 0 ≤ measureFail2 r := measureFail2_nonneg_local hr0 hr1
  unfold jointFailProb
  nlinarith [mul_nonneg hP0 hq0]

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.joint_fail_below_physical` with the stated hypotheses. -/
theorem joint_fail_below_physical {p r : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbound : P3 p + 6 * r ^ 2 < p) :
    jointFailProb p r < p := by
  have hle := jointFailProb_le_add (le_of_lt h0) (le_of_lt h1) hr0 hr1
  have hqle : measureFail2 r ≤ 6 * r ^ 2 := measureFail2_le r hr0 hr1
  linarith

/-- Source contract for `QecReproduction.MeasurementNoiseThreshold.joint_fail_below_physical_of_r_sq` with the stated hypotheses. -/
theorem joint_fail_below_physical_of_r_sq {p r : ℝ}
    (h0 : 0 < p) (h1 : p < 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r ^ 2 < (p - P3 p) / 6) :
    jointFailProb p r < p := by
  have hP3lt : P3 p < p := repetition3_improves_below_half h0 h1
  have hbound : P3 p + 6 * r ^ 2 < p := by nlinarith
  exact joint_fail_below_physical h0 h1 hr0 hr1 hbound

end MeasurementNoiseThreshold

end QecReproduction
