module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Measurement-failure probability bound

For one syndrome bit measured three times with independent error probability
`r`, the failure event "at least two measurements are wrong" has polynomial

`measureFail1 r = 3 r^2 (1-r) + r^3 = 3 r^2 - 2 r^3`.

For two independent syndrome bits, the probability that at least one bit fails
is `measureFail2 r = 2 q - q^2` with `q = measureFail1 r`.  This file proves
`measureFail1 r ≤ 3 r^2` and `measureFail2 r ≤ 6 r^2` for `0 ≤ r ≤ 1`.

The overall toy failure estimate is the sum
`P3 p + measureFail2 r` (at least two data X errors plus a syndrome-measurement
failure).  The data term `P3 p` is formalized separately, but this file does
not formalize a probability space, independence, or the joint product
distribution of data and measurement errors.  In particular it does not claim
a complete probability bound or a quantum threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace MeasurementFailureBound

/-- Probability that a single syndrome bit is wrong in at least two of three
independent measurements, each with error probability `r`. -/
def measureFail1 (r : ℝ) : ℝ :=
  3 * r ^ 2 * (1 - r) + r ^ 3

/-- Probability that at least one of two independent syndrome bits fails,
where each bit fails with probability `measureFail1 r`. -/
def measureFail2 (r : ℝ) : ℝ :=
  2 * measureFail1 r - (measureFail1 r) ^ 2

/-- Source contract for `QecReproduction.MeasurementFailureBound.measureFail1_eq` with the stated hypotheses. -/
lemma measureFail1_eq (r : ℝ) :
    measureFail1 r = 3 * r ^ 2 - 2 * r ^ 3 := by
  unfold measureFail1
  ring

/-- Source contract for `QecReproduction.MeasurementFailureBound.measureFail1_eq_complement` with the stated hypotheses. -/
lemma measureFail1_eq_complement (r : ℝ) :
    measureFail1 r = 1 - (1 - r) ^ 3 - 3 * r * (1 - r) ^ 2 := by
  unfold measureFail1
  ring

/-- Source contract for `QecReproduction.MeasurementFailureBound.measureFail1_le` with the stated hypotheses. -/
lemma measureFail1_le (r : ℝ) (h0 : 0 ≤ r) (_h1 : r ≤ 1) :
    measureFail1 r ≤ 3 * r ^ 2 := by
  rw [measureFail1_eq]
  have hcube : 0 ≤ r ^ 3 := by positivity
  nlinarith

/-- Source contract for `QecReproduction.MeasurementFailureBound.measureFail2_le` with the stated hypotheses. -/
lemma measureFail2_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    measureFail2 r ≤ 6 * r ^ 2 := by
  have hq : measureFail1 r ≤ 3 * r ^ 2 := measureFail1_le r h0 h1
  have hsq : 0 ≤ (measureFail1 r) ^ 2 := sq_nonneg _
  unfold measureFail2
  nlinarith

end MeasurementFailureBound

end QecReproduction
