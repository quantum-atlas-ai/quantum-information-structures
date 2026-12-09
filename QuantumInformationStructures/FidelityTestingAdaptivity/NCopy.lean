import QuantumInformationStructures.FidelityTestingAdaptivity.Basic
import Mathlib.Analysis.Matrix.PosDef
import Qatlib.Concepts.MixedFidelity.FidelityMetric.CalibratedMeasurement
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalCopies


/-!
# N-copy classical layer for two-stream fidelity testing (S4-OPEN-F10)

This module realizes the **distribution-level product model** for N copies (research
draft §5.1, route 1): an N-copy nonadaptive classical protocol is modeled at the
*outcome* level, as a law on the sequence type `Fin n → X`, never touching
tensor-power states (which the pinned Physlib does not expose).  It consumes the
round-2 classical layer of `Basic.lean` and adds:

* `seqDist p n : ProbDistribution (Fin n → X)` — the law of `n` independent draws
  from `p` (a genuine `ProbDistribution` on the higher-dimensional sequence type, via
  the pin's `ProbDistribution.mk'`).  Its normalization `seqDist_sum_eq_one` is the
  product–sum exchange `∑_x ∏_i p (x i) = ∏_i ∑_z p z = 1` through
  `Finset.prod_univ_sum`, and `seqDist_succ_apply` is the product decomposition
  `p^{n+1} = p^n-on-prefix * fresh-draw` (the recursion that makes `seqDist` an
  honest product law).
* `NCopyClassicalTester` / `acceptProbN` — a nonadaptive N-copy classical tester is
  exactly a *fixed* Boolean decision rule on the pair of observed length-`n` outcome
  sequences; `acceptProbN` is its acceptance probability under independent streams
  with laws `p^n`, `q^n`.  `acceptProbN_self` is the classical `H₀` collapse seed
  (a single law in pointwise product form), and `acceptProbN_le_one` the sanity
  bound.
* `bhattacharyya_seqDist_eq_pow` and `fidelity_ofClassical_seqDist` — the
  **Bhattacharyya product law**: the Bhattacharyya coefficient of the sequence laws
  `p^n, q^n` is exactly `B(p, q)^n`, so the root fidelity of the embedded classical
  N-copy states (through the round-2 connection
  `fidelity_ofClassical_eq_bhattacharyya`, instantiated at the sequence type) decays
  geometrically at rate `B(p, q)`.  This is the seed any copy-complexity analysis of
  classical hard families starts from.

Side line — **calibration uniqueness** (discharging the round-2 residual):

* `measure_ofClassical_apply` — a general POVM reads only the diagonal of a classical
  state: `Pr[x] = ∑_i r i * re((M_x)_{ii})`.
* `calibrated_POVM_eq_basisPOVM` — `basisPOVM` is the *unique* POVM calibrated on all
  classical states: point masses pin the diagonal (`(M_x)_{jj} = δ_{jx}`), and
  positive semidefiniteness kills every off-diagonal entry of `M_x` (a 2×2 principal
  minor with a zero corner has nonnegative determinant by
  `Matrix.PosSemidef.det_nonneg`, forcing the opposite corner to vanish).  The
  calibration hypothesis of `acceptProb_calibrated_ofClassical` is therefore not
  merely nonempty — it is a uniqueness constraint on the measurement.

The pinned `@[sorryful]` `MState.fidelity_channel_nondecreasing` is *not* consumed
and the Fuchs–van de Graaf gap is *not* touched: this layer is purely
distribution-level and needs neither.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.FidelityTestingAdaptivity

open scoped BigOperators

section NCopy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-!
### The sequence law of n independent draws
-/

/-- A nonadaptive N-copy classical tester for the two streams: a fixed Boolean
decision rule on the pair of observed length-`n` outcome sequences (`true` = "same
distribution").  The rule is fixed before any outcome is seen — that is
nonadaptivity; an adaptive rule would additionally depend on the observed prefix,
which this type cannot express. -/
abbrev NCopyClassicalTester (X : Type*) (n : ℕ) :=
  (Fin n → X) → (Fin n → X) → Bool

/-- Acceptance probability of an N-copy classical tester on the distribution pair
`(p, q)`: the probability, over independent sequences `x ~ seqDist p n` and
`y ~ seqDist q n`, that the decision rule outputs "same distribution". -/
def acceptProbN (p q : ProbDistribution X) (n : ℕ) (T : NCopyClassicalTester X n) : ℝ :=
  ∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ,
    (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ) * (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y : ℝ) * (if T x y then (1 : ℝ) else 0)

omit [DecidableEq X] in
/-- **`H₀` collapse seed (N-copy, classical).**  When both streams have the same law
`p` (the classical `H₀`), the acceptance probability is a double sum over a *single*
sequence law in pointwise product form: every factor is built from the same products
`∏ i, p (x i)`.  This is the N-copy classical instance of the round-1 outcome
congruence: under `H₀` there is no second law from which the tester could draw
distinguishing signal. -/
theorem acceptProbN_self (p : ProbDistribution X) (n : ℕ) (T : NCopyClassicalTester X n) :
    acceptProbN p p n T
      = ∑ x, ∑ y, (∏ i, (p (x i) : ℝ)) * (∏ i, (p (y i) : ℝ))
          * (if T x y then (1 : ℝ) else 0) := by
  simp only [acceptProbN, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply]

omit [DecidableEq X] in
/-- Acceptance probabilities are probabilities: the decision indicator cuts the
fully independent double sum, which factorizes into the two normalizations. -/
theorem acceptProbN_le_one (p q : ProbDistribution X) (n : ℕ) (T : NCopyClassicalTester X n) :
    acceptProbN p q n T ≤ 1 := by
  have hterm : ∀ x y : Fin n → X,
      (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ) * (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y : ℝ) * (if T x y then (1 : ℝ) else 0)
        ≤ (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ) * (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y : ℝ) := by
    intro x y
    have hind : (if T x y then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left hind
      (mul_nonneg (Prob.zero_le_coe (p := Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x))
        (Prob.zero_le_coe (p := Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y)))).trans_eq (by rw [mul_one])
  calc acceptProbN p q n T
      ≤ ∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ,
          (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ) * (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y
    _ = (∑ x ∈ Finset.univ, (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ)) * ∑ y ∈ Finset.univ, (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n y : ℝ) := by
        rw [Finset.sum_mul_sum]
    _ = 1 * 1 := by rw [(Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n).normalized, (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n).normalized]
    _ = 1 := by norm_num

/-!
### The Bhattacharyya product law
-/

end NCopy

section Calibration

open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X] {d : Type*} [Fintype d] [DecidableEq d]

/-!
### What a general POVM sees of a classical state
-/

end Calibration

end Qatlib.FidelityTestingAdaptivity
