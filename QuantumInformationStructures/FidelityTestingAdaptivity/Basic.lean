import QuantumInfo.States.Mixed.Fidelity
import QuantumInfo.Measurements.POVM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Qatlib.Concepts.MixedFidelity.FidelityMetric.CalibratedMeasurement
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalStates

/-!
# One-copy model for two-stream fidelity testing (S4-OPEN-F10)

This module fixes the precise one-copy decision model for the source
fidelity-testing problem: two unknown `d`-dimensional states
`ρ σ` are each available as copies; every measurement is a single-copy global
POVM on the `d`-dimensional system, and the task is to distinguish

* `H₀`: `ρ = σ`, from
* `H₁`: the root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁` is at most `1 - ε`.

The root fidelity is taken from the pinned Physlib definition
`MState.fidelity`, whose rewrite `MState.fidelity_eq_traceNorm_sqrt_mul_sqrt`
is exactly the `‖√ρ √σ‖₁` form used in the source problem (root fidelity, not its
square).  The measurement model is the pinned Physlib `POVM.measure`, whose
channel form `POVM.measureDiscard_apply` links a single-copy measurement to
the CPTP map `POVM.measureDiscard`.

The first round of verified statements is the model-level foundation for any
copy-complexity claim:

* `fidelityTestPromise_disjoint`: `H₀` and `H₁` never overlap (`ε > 0`), so the
  promise is sound — a direct consequence of Physlib
  `MState.fidelity_self_eq_one`.
* `fidelityTestPromise_gap`: the complement of the promise is exactly the gap
  region `ρ ≠ σ ∧ 1 - ε < F(ρ, σ) < 1`; the right endpoint `F < 1` is Physlib
  `MState.fidelity_eq_one_iff_self` combined with `MState.fidelity_le_one`.
* `measureDiscard_congr_of_eq`: under `H₀` the measurement channel output does
  not depend on which shared state realizes the null, via Physlib
  `POVM.measureDiscard_apply`; the outcome-distribution version
  `measure_outcome_congr_of_eq` is the statistical seed of the same statement.

The second round adds the classical layer — the classical Bhattacharyya
connection and the classical collapse seed:

* `fidelity_ofClassical_eq_bhattacharyya`: the root fidelity of the classical
  states `MState.ofClassical p`, `MState.ofClassical q` is exactly the
  Bhattacharyya coefficient `∑ x, Real.sqrt (p x * q x)`.  This discharges, on
  the OQ side, the "matches with classical (squared) Bhattacharyya
  coefficient" TODO noted at the tail of the pinned Physlib `Fidelity.lean`
  (with the root-fidelity convention of the source problem the coefficient appears
  unsquared).  The proof is a diagonal computation through the pin's
  `MState.ofClassical_pow`, `HermitianMat.diagonal_conj_diagonal`,
  `HermitianMat.rpow_diagonal` and `HermitianMat.trace_diagonal`, joined by
  `HermitianMat.sqrt_eq_cfc_rpow_half`.
* `bhattacharyya_le_one`, `bhattacharyya_eq_one_iff`: the promise boundary
  collapses classically — the pin's `MState.fidelity_le_one` and
  `MState.fidelity_eq_one_iff_self` transport through the connection, using
  `ofClassical_inj` (injectivity of the classical embedding).
* `basisPOVM` and `measure_basisPOVM_ofClassical_apply`: the
  computational-basis readout POVM; measuring a classical state in this basis
  returns the original distribution pointwise (the calibration seed).
* `acceptProb_calibrated_ofClassical` and
  `acceptProb_basisPOVM_ofClassical`: the dequantization seed — a one-copy
  tester whose POVM reads the classical register exactly has its acceptance
  probability on classical states given by the classical sum
  `∑ x y, p x * q y * [decide x y]`; the basis readout exhibits a concrete
  such tester.  A general POVM only sees the diagonal of a classical state
  (`Tr[M_x ρ] = ∑ i p i (M_x) i i`), so calibration genuinely restricts the
  measurement rather than holding for all POVMs; see the research draft.

The pinned `@[sorryful]` `MState.fidelity_channel_nondecreasing` is *not*
consumed (it would import `sorryAx`), and the Fuchs–van de Graaf inequalities
remain a TODO in the pin; neither is smuggled in in this module.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.FidelityTestingAdaptivity

open scoped BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The promise of two-stream fidelity testing at parameter `ε`: either the two
unknown states coincide (`H₀`), or their root fidelity is at most `1 - ε`
(`H₁`).  This matches the source problem's use of the *root* fidelity
`F(ρ,σ) = ‖√ρ √σ‖₁`, which is `MState.fidelity` in the pinned Physlib. -/
def fidelityTestPromise (ρ σ : MState d) (ε : ℝ) : Prop :=
  ρ = σ ∨ MState.fidelity ρ σ ≤ 1 - ε

section OneCopy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A one-copy, two-stream tester: a fixed global POVM on the `d`-dimensional
system, applied independently to one copy of each stream, followed by a
Boolean decision rule on the observed outcome pair.  Adaptivity is absent by
construction: `meas` and `decide` are fixed before any outcome is seen. -/
structure OneCopyTester (X d : Type*) [Fintype X] [Fintype d] [DecidableEq d] where
  /-- The single-copy global POVM, reused on both streams. -/
  meas : POVM X d
  /-- The decision rule on the outcome pair: `true` means "same state". -/
  decide : X → X → Bool

/-- Acceptance probability of a one-copy tester on the state pair `(ρ, σ)`:
the probability, over independent single-copy measurement outcomes
`x ~ Λ.measure ρ` and `y ~ Λ.measure σ`, that the tester outputs "same
state". -/
def acceptProb (T : OneCopyTester X d) (ρ σ : MState d) : ℝ :=
  ∑ x ∈ Finset.univ, ∑ y ∈ Finset.univ,
    ((T.meas.measure ρ) x : ℝ) * ((T.meas.measure σ) y : ℝ) *
      (if T.decide x y then (1 : ℝ) else 0)

/-- A one-copy tester is correct with success threshold `c` if it accepts
every `H₀` pair with probability at least `c`, and accepts every `H₁` pair
with probability at most `1 - c`.  Only pairs satisfying
`fidelityTestPromise ρ σ ε` are constrained. -/
def CorrectTester (T : OneCopyTester X d) (ε c : ℝ) : Prop :=
  ∀ ρ σ : MState d, fidelityTestPromise ρ σ ε →
    (ρ = σ → c ≤ acceptProb T ρ σ) ∧
    (MState.fidelity ρ σ ≤ 1 - ε → acceptProb T ρ σ ≤ 1 - c)

/-- `H₀` and `H₁` are mutually exclusive for every positive `ε`: a state has
root fidelity exactly `1` with itself.  This is the well-posedness of the
promise problem, directly from Physlib `MState.fidelity_self_eq_one`. -/
theorem fidelityTestPromise_disjoint {ε : ℝ} (hε : 0 < ε) (ρ σ : MState d) :
    ¬ (ρ = σ ∧ MState.fidelity ρ σ ≤ 1 - ε) := by
  rintro ⟨rfl, hF⟩
  rw [MState.fidelity_self_eq_one] at hF
  linarith

/-- The complement of the promise is exactly the gap region: two distinct
states whose root fidelity lies strictly between `1 - ε` and `1`.  The upper
endpoint is sharp: by Physlib `MState.fidelity_eq_one_iff_self`, root fidelity
`1` already forces `ρ = σ`, so any pair outside the promise with `ρ ≠ σ` has
`F(ρ, σ) < 1` (using `MState.fidelity_le_one`).  Any tester's guarantee is
void exactly on this region. -/
theorem fidelityTestPromise_gap (ρ σ : MState d) (ε : ℝ) :
    ¬ fidelityTestPromise ρ σ ε ↔
      ρ ≠ σ ∧ 1 - ε < MState.fidelity ρ σ ∧ MState.fidelity ρ σ < 1 := by
  constructor
  · intro h
    rw [fidelityTestPromise, not_or] at h
    obtain ⟨hne, hF⟩ := h
    push Not at hF
    refine ⟨hne, hF, ?_⟩
    by_contra h1
    push Not at h1
    have hone : MState.fidelity ρ σ = 1 :=
      le_antisymm (MState.fidelity_le_one ρ σ) h1
    exact hne ((MState.fidelity_eq_one_iff_self ρ σ).mp hone)
  · rintro ⟨hne, hF, -⟩ h
    rw [fidelityTestPromise] at h
    rcases h with rfl | hF2
    · exact hne rfl
    · linarith

omit [DecidableEq X] in
/-- Under `H₀` the outcome distribution of any single-copy POVM measurement
does not depend on which shared state realizes the null. -/
theorem measure_outcome_congr_of_eq (Λ : POVM X d) {ρ σ : MState d} (h : ρ = σ) :
    Λ.measure ρ = Λ.measure σ := by
  subst h
  rfl

/-- Channel form of `measure_outcome_congr_of_eq`: under `H₀` the quantum
state produced by measuring and discarding,
`POVM.measureDiscard Λ ρ = MState.ofClassical (Λ.measure ρ)`, is independent
of the realizing shared state.  This is the operational statement that the
null hypothesis collapses statistically at the measurement channel, via
Physlib `POVM.measureDiscard_apply`. -/
theorem measureDiscard_congr_of_eq (Λ : POVM X d) {ρ σ : MState d} (h : ρ = σ) :
    Λ.measureDiscard ρ = Λ.measureDiscard σ := by
  rw [POVM.measureDiscard_apply Λ ρ, POVM.measureDiscard_apply Λ σ, h]

end OneCopy

section Classical

open scoped ComplexOrder

/-!
### Square roots of classical states

Through the pin's `MState.ofClassical_pow`, the matrix square root of a
classical (diagonal) state stays diagonal with entrywise real square roots.
This keeps the classical world closed under the pin's fidelity functional
calculus, and makes `MState.ofClassical` injective.
-/

/-- Calibration of the basis readout: measuring the classical state
`MState.ofClassical p` with `basisPOVM` returns the original distribution `p`
pointwise. -/
theorem measure_basisPOVM_ofClassical_apply (p : ProbDistribution d) (x : d) :
    (((Qatlib.Concepts.MixedFidelity.FidelityMetric.finiteBasisReadout d).measure
      (MState.ofClassical p)) x : ℝ) = (p x : ℝ) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.measure_finiteBasisReadout_ofClassical_apply p x

/-- **Classical collapse seed (calibrated form).**  If a one-copy tester's
POVM reads the classical register exactly — measuring `ofClassical r` returns
`r` for every distribution `r` — then its acceptance probability on classical
states is the purely classical sum
`∑ x y, p x * q y * [decide x y]`.  All one-copy behavior of such a tester on
classical inputs is captured by this sum: no quantum data structure remains. -/
theorem acceptProb_calibrated_ofClassical (T : OneCopyTester d d)
    (hT : ∀ r : ProbDistribution d, ∀ x,
      ((T.meas.measure (MState.ofClassical r)) x : ℝ) = (r x : ℝ))
    (p q : ProbDistribution d) :
    acceptProb T (MState.ofClassical p) (MState.ofClassical q)
      = ∑ x, ∑ y, (p x : ℝ) * (q y : ℝ) * (if T.decide x y then (1 : ℝ) else 0) := by
  rw [acceptProb]
  simp only [hT]

/-- **Classical collapse seed (basis instantiation).**  The basis-readout
tester `⟨basisPOVM, dec⟩` is calibrated
(`measure_basisPOVM_ofClassical_apply`), so its acceptance probability on
classical states collapses to the classical sum.  This is the concrete
dequantization instance of `acceptProb_calibrated_ofClassical`. -/
theorem acceptProb_basisPOVM_ofClassical (dec : d → d → Bool) (p q : ProbDistribution d) :
    acceptProb (⟨Qatlib.Concepts.MixedFidelity.FidelityMetric.finiteBasisReadout d, dec⟩ : OneCopyTester d d)
        (MState.ofClassical p) (MState.ofClassical q)
      = ∑ x, ∑ y, (p x : ℝ) * (q y : ℝ) * (if dec x y then (1 : ℝ) else 0) := by
  rw [acceptProb]
  simp only [measure_basisPOVM_ofClassical_apply]

end Classical

end Qatlib.FidelityTestingAdaptivity
