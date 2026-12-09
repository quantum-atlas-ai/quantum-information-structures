module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.ThreeQubitCodeCorrection
public import QuantumInformationStructures.QecReproduction.TolerantSyndromeExtraction

/-!
# Measurement-noise-tolerant correction for the 3-qubit code

This file connects the finite 3-qubit bit-flip correction table with repeated
syndrome extraction.  The true syndrome is encoded as two Boolean bits
(`true` = `+1`, `false` = `-1`):

* no data error: `(true, true)`;
* `X1`: `(false, true)`;
* `X2`: `(false, false)`;
* `X3`: `(true, false)`.

For each syndrome bit, three noisy measurements are combined by majority vote.
If at most one of the three measurements for each bit is wrong, majority vote
returns the true bit.  The resulting two-bit syndrome is decoded and the
corresponding `X` correction is applied.  Hence one data `X` error together
with at most one measurement error per syndrome bit is corrected on `enc0`.

This is a finite deterministic toy for one data error and independent syndrome
measurement errors.  It is not a fault-tolerant quantum circuit, does not cover
two or more data errors, code families, measurement models beyond the finite
majority-vote toy, or a quantum threshold theorem.

The following probability expression is recorded but not formalized here:
with data error rate `p` and independent per-measurement error rate `r`, the
failure event (at least two data `X` errors, or at least two wrong measurements
for one syndrome bit) has the loose union upper bound
`P3 p + 6 * r^2` (or the sharper per-bit term `3*r^2 - 2*r^3`, used twice).
The deterministic theorem below covers the complementary event for a single
data error.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace MeasurementNoiseTolerantCode

open ThreeQubitCodeCorrection
open TolerantSyndromeExtraction

/-- Encoded syndrome bits: `true` denotes `+1`, `false` denotes `-1`. -/
def trueSyndrome : Fin 4 → Bool × Bool :=
  ![(true, true), (false, true), (false, false), (true, false)]

/-- Decode the two syndrome bits to the corresponding error index. -/
def decode : Bool × Bool → Fin 4
  | (true, true) => 0
  | (false, true) => 1
  | (false, false) => 2
  | (true, false) => 3

/-- Source contract for `QecReproduction.MeasurementNoiseTolerantCode.decode_trueSyndrome` with the stated hypotheses. -/
lemma decode_trueSyndrome (i : Fin 4) : decode (trueSyndrome i) = i := by
  fin_cases i <;> rfl

/-- Source contract for `QecReproduction.MeasurementNoiseTolerantCode.trueSyndrome_zero` with the stated hypotheses. -/
lemma trueSyndrome_zero : trueSyndrome 0 = (true, true) := rfl
/-- Source contract for `QecReproduction.MeasurementNoiseTolerantCode.trueSyndrome_one` with the stated hypotheses. -/
lemma trueSyndrome_one : trueSyndrome 1 = (false, true) := rfl
/-- Source contract for `QecReproduction.MeasurementNoiseTolerantCode.trueSyndrome_two` with the stated hypotheses. -/
lemma trueSyndrome_two : trueSyndrome 2 = (false, false) := rfl
/-- Source contract for `QecReproduction.MeasurementNoiseTolerantCode.trueSyndrome_three` with the stated hypotheses. -/
lemma trueSyndrome_three : trueSyndrome 3 = (true, false) := rfl

/-- The decoder's correction undoes any one of the four single-error patterns
when the true syndrome is known. -/
lemma recover_of_trueSyndrome (i : Fin 4) :
    (errOp (decode (trueSyndrome i))).mulVec ((errOp i).mulVec enc0) = enc0 := by
  fin_cases i <;>
    simp [decode, trueSyndrome, errOp, X1_sq, X2_sq, X3_sq,
      Matrix.one_mulVec]

/-- Majority vote recovers one true syndrome bit from at most one error among
its three measurements. -/
lemma majority3_noisy (s : Bool) (m : Fin 3 → Bool)
    (h : AtMostOneError s m) : majority3 m = s :=
  majority3_tolerates_at_most_one_error s m h

/-- With at most one error per repeated syndrome bit, majority vote recovers
the true two-bit syndrome. -/
lemma majority_trueSyndrome (i : Fin 4) (m1 m2 : Fin 3 → Bool)
    (h1 : AtMostOneError (trueSyndrome i).1 m1)
    (h2 : AtMostOneError (trueSyndrome i).2 m2) :
    tolerantSyndrome m1 m2 = trueSyndrome i :=
  tolerantSyndrome_correct_at_most_one
    (trueSyndrome i).1 (trueSyndrome i).2 m1 m2 h1 h2

/-- End-to-end deterministic correction with noisy syndrome measurements:
one data `X` error and at most one measurement error per syndrome bit. -/
theorem measurement_noise_tolerant_recovery (i : Fin 4)
    (m1 m2 : Fin 3 → Bool)
    (h1 : AtMostOneError (trueSyndrome i).1 m1)
    (h2 : AtMostOneError (trueSyndrome i).2 m2) :
    (errOp (decode (tolerantSyndrome m1 m2))).mulVec
      ((errOp i).mulVec enc0) = enc0 := by
  rw [majority_trueSyndrome i m1 m2 h1 h2]
  exact recover_of_trueSyndrome i

end MeasurementNoiseTolerantCode

end QecReproduction
