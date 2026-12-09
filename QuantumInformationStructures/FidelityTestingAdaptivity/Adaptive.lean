import QuantumInformationStructures.FidelityTestingAdaptivity.ClassicalGap
import Batteries.Data.Fin.Lemmas
import Mathlib.Algebra.Order.Ring.Pow
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalCopies
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalStates


/-!
# Adaptive testers and the "adaptivity does not help" event-level theorem (S4-OPEN-F10)

This module adds the **adaptive layer** to the fidelity-testing line (round 6):
a faithful minimal model of a *two-stream adaptive* classical tester with
horizon `n`, the extraction of its **induced accept rule**, and the proof that
adaptivity does not improve any of the round-4/5 tester gap bounds — because
every adaptive tester's acceptance probability *is* the acceptance probability
of a nonadaptive tester, namely that of its induced accept rule.

The model (main line a):

* `AdaptiveTester X n` — a prefix-dependent decision rule: after every `k < n`
  paired observations the rule sees both length-`k` prefixes and may output an
  early verdict (`AdaptiveDecision = Option Bool`, `none` = continue, `some b`
  = stop and output `b`); if no early verdict fires, the fallback `final`
  decides on the full sequence pair.  This mirrors the pinned frozen
  `AdaptiveTest26` vocabulary (`AdaptiveStrategy`: history-dependent choices,
  final decision on the full record) at the classical distribution level.
* `seqPrefix x k hk` — the length-`k` prefix of a length-`n` sequence
  (`Fin.castLE` embedding).
* `firstVerdict R x y` — the walk: the first early verdict fired along the
  paired prefixes of the observed sequences (`Fin.findSome?` over `Fin n`).
* `inducedAccept R` — the **accept-set extraction**: the Boolean function on
  the sequence-pair space obtained by simulating the adaptive rule (`Option.getD`
  with the fallback).
* `acceptProbA p q n R` — the acceptance probability under the independent
  joint law, defined *as* `acceptProbN` of the induced rule, so that the
  bridge `acceptProbA_eq_acceptProbN` is definitional.
* `ofNonadaptive T` / `inducedAccept_ofNonadaptive` — every nonadaptive tester
  is the induced rule of a never-stopping adaptive tester (the nonadaptive
  class embeds; conversely, by construction, every adaptive tester's induced
  rule is a plain two-sequence Boolean function).

Adaptivity does not help (main line b):

* `acceptProbA_gap_le_half_tvDist` — every adaptive tester's acceptance gap is
  at most *half* the TV distance of the joint laws: round 5's tight
  nonadaptive bound transfers verbatim through the induced rule.
* `acceptProbA_gap_le` — composing with product subadditivity and the
  sequence-type Fuchs–van de Graaf bound: the gap is at most
  `√(1 − B(p,q)^{2n})` — the same geometric Bhattacharyya decay bound as the
  nonadaptive class.  **Honest scope**: this is no-help at the *accept-event*
  level at fixed horizon `n`; the model evaluates the acceptance probability
  under the full-horizon joint law regardless of when the walk stops, so
  early-stopping *sample savings*, randomized/seeded rules, and adaptive
  *stream scheduling* (choosing which stream to draw next) are not analyzed
  and remain residuals.

Explicit algebraic copy-complexity corollaries (main line c):

* `acceptProbN_gap_le_sqrt` — the sharp nonadaptive bound
  `gap ≤ √(1 − B^{2n})`, improving round 4's `acceptProbN_gap_le` by the
  factor 2 through round 5's half-TV bound; `half_tvJoint_le_sqrt` is the
  shared algebraic link.
* `testerGap_pow_sharp` — the sharp copy-complexity seed
  `B(p,q)^{2n} ≤ 1 − (2c−1)²`, improving round 4's
  `testerGap_copyComplexity_seed` constant `4 → 1` (numerically tight: the
  Pythagorean family at `n = 1` attains equality).
* `testerGap_hard_pair_linear` — the **explicit linear n-bound**: if a
  *δ-hard* pair (`1 − δ ≤ B(p,q)`) is distinguished at level `c ≥ 1/2`, then
  `(2c−1)² ≤ 2 n δ`, i.e. `n ≥ (2c−1)² / (2δ)` — the algebraic form of
  `n = Ω(1/δ)` at constant confidence, via Bernoulli's inequality
  (`one_add_mul_le_pow`).  Note the hypothesis is the *hardness* side
  `1 − δ ≤ B`, not the H₁ promise `B ≤ 1 − ε`: the memo's literal chain
  `B ≤ 1 − ε ⟹ (1−ε)^{2n} ≤ 1 − (2c−1)²/4` is invalid (a disjoint pair with
  small `ε` is a counterexample — verified numerically in §7), and the honest
  statement constrains *hard* pairs at or near the H₁ boundary
  `B = 1 − ε`, where `δ = ε`.
* `adaptiveTesterGap_hard_pair_linear` — the adaptive twin of the linear
  n-bound through the bridge: adaptivity does not improve the explicit
  copy-complexity lower bound either.

Round 7 — **early stopping and randomization close the classical accept-event
layer** (sections `EarlyStopping` and `Randomized` below):

* `stoppingTime` — the walk's stopping time: the minimal prefix index at which
  the early-verdict rule fires (`Fin.find?` over the horizon; `none` = the
  walk runs to the horizon and `final` decides).  `firstVerdict_eq_bind_stoppingTime`
  is the exact bridge to the round-6 walk, `stoppingTime_eq_some_iff` the
  minimality specification, `firstVerdict_eq_step_at_stopping` the fired-verdict
  identity.
* `stoppingTime_prefix_determined` — **early stopping is prefix-local**: a
  verdict fired at index `k` depends only on the first `k` paired samples;
  continuations that agree up to `k` get the same stopping index and the same
  verdict, *even though the fallback `final` is never consulted*.
* `acceptProbA_earlyStop_eq_fullLength` — **early stopping does not change the
  full-length acceptance probability**: an early-stopping tester and its
  never-stopping full-draw reimplementation (`ofNonadaptive (inducedAccept R)`)
  have identical acceptance probability on every distribution pair.  Early
  stopping changes the computation path (which samples are *read*), never the
  accept event (whose probability is evaluated under the full-horizon joint
  law), so every full-length bound of rounds 4–6 constrains early-stopping
  strategies verbatim.  Honest scope: accept-probability level only —
  *average-sample* savings need a copy ledger (research draft §5.6/§8.14).
* `adaptiveTesterGap_hard_pair_horizon` — the horizon reading
  `n ≥ (2c−1)²/(2δ)` of the linear n-bound.
* `RandTester` / `acceptProbRand` — randomized (seed-mixture) testers: a seed
  law selects a deterministic tester before any sample is drawn (the classical
  counterpart of the frozen `RandomizedNonAdaptiveStrategy` vocabulary).
  `mixture_le` is the linear-exchange core (an average cannot exceed the sup of
  its components), `acceptProbRand_gap_eq` the exact linearity of the gap, and
  `acceptProbRand_gap_le_half_tvDist` / `acceptProbRand_gap_le_sqrt` the
  transfer: **randomization does not improve any deterministic tester bound**.
* `RandAdaptiveTester` / `acceptProbRandA_eq` / `acceptProbRandA_gap_le_sqrt` /
  `randAdaptiveTesterGap_hard_pair_linear` — the same for seeded *adaptive*
  testers through the induced-accept bridge (via the shared algebraic tail
  `cap_sqrt_hard_pair_linear`), closing the strongest randomized class.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.FidelityTestingAdaptivity

open scoped BigOperators

section AdaptiveModel

variable {X : Type*} [Fintype X]

/-!
### The adaptive tester model
-/

/-- The per-step decision of an adaptive tester after seeing the paired
prefixes: `none` = draw the next paired sample and continue, `some b` = stop
and output the verdict `b`. -/
abbrev AdaptiveDecision := Option Bool

/-- An **adaptive two-stream classical tester with horizon `n`**: a rule that,
after every `k < n` paired observations, sees both length-`k` prefixes and may
output an early verdict (`step`), plus a fallback verdict on the full
sequence pair (`final`, consulted when no early verdict fired).  The decision
at every point may depend on everything seen so far — that is adaptivity; a
nonadaptive tester is the special case whose `step` never fires
(`ofNonadaptive`). -/
structure AdaptiveTester (X : Type*) (n : ℕ) where
  /-- The early-verdict rule on paired prefixes of length `k < n`:
  `none` = continue, `some b` = stop with verdict `b`. -/
  step : (k : ℕ) → (Fin k → X) → (Fin k → X) → AdaptiveDecision
  /-- The fallback verdict once the horizon is reached without an early
  verdict: a Boolean function of the two full observed sequences. -/
  final : (Fin n → X) → (Fin n → X) → Bool

/-- The length-`k` prefix of a length-`n` sequence (`k ≤ n`), via the
`Fin.castLE` embedding — the observation available to an adaptive rule after
`k` paired draws. -/
def seqPrefix {n : ℕ} (x : Fin n → X) (k : ℕ) (hk : k ≤ n) : Fin k → X :=
  fun i => x (Fin.castLE hk i)

/-- The walk: the first early verdict that the adaptive rule outputs along
the paired prefixes of the observed sequence pair — `Fin.findSome?` over the
horizon indices `Fin n` (i.e. prefix lengths `k = 0, …, n − 1`). -/
def firstVerdict {n : ℕ} (R : AdaptiveTester X n) (x y : Fin n → X) : Option Bool :=
  Fin.findSome? fun k : Fin n =>
    R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
      (seqPrefix y k.val (Nat.le_of_lt k.isLt))

/-- **The induced accept rule**: the Boolean function on the sequence-pair
space obtained by simulating the adaptive rule — the first early verdict, or
the fallback if the walk never stops.  Whatever the prefix-dependent rule
does, its final "accept" event is this plain two-sequence Boolean function,
which is exactly why the nonadaptive tester bounds transfer. -/
def inducedAccept {n : ℕ} (R : AdaptiveTester X n) :
    (Fin n → X) → (Fin n → X) → Bool :=
  fun x y => (firstVerdict R x y).getD (R.final x y)

/-- Acceptance probability of an adaptive tester on the distribution pair
`(p, q)`: the probability, over independent sequences `x ~ pⁿ` and `y ~ qⁿ`,
that the induced accept rule outputs "same distribution".  Defined directly as
the acceptance probability of the induced nonadaptive rule — the round's
conceptual point, recorded as the definitional bridge
`acceptProbA_eq_acceptProbN`. -/
def acceptProbA (p q : ProbDistribution X) (n : ℕ) (R : AdaptiveTester X n) : ℝ :=
  acceptProbN p q n (inducedAccept R)

/-- The never-stopping adaptive tester induced by a nonadaptive rule: the
early-verdict field is constantly `none`, so the fallback `final` — the
nonadaptive rule itself — always decides. -/
def ofNonadaptive {n : ℕ} (T : NCopyClassicalTester X n) : AdaptiveTester X n where
  step := fun _ _ _ => none
  final := T

omit [Fintype X] in
/-- The embedding bridge: a never-stopping adaptive tester's induced accept
rule is exactly the nonadaptive rule it wraps (the walk finds no early
verdict, so the fallback decides). -/
theorem inducedAccept_ofNonadaptive {n : ℕ} (T : NCopyClassicalTester X n) :
    inducedAccept (ofNonadaptive T) = T := by
  funext x y
  show (firstVerdict (ofNonadaptive T) x y).getD (T x y) = T x y
  have hnone : firstVerdict (ofNonadaptive T) x y = none := by
    refine Fin.findSome?_eq_none_iff.mpr fun k => ?_
    rfl
  rw [hnone]
  rfl

/-- **The definitional bridge.**  An adaptive tester's acceptance probability
*is* the acceptance probability of a nonadaptive tester — the one given by its
induced accept rule.  Every bound proved for `NCopyClassicalTester`s therefore
applies to adaptive testers verbatim; this is the precise sense in which
adaptivity does not help at the accept-event level. -/
theorem acceptProbA_eq_acceptProbN (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbA p q n R = acceptProbN p q n (inducedAccept R) :=
  rfl

end AdaptiveModel

section EarlyStopping

variable {X : Type*} [Fintype X]

/-!
### Early stopping: the stopping time and what it cannot change

The round-6 model evaluates `acceptProbA` under the full-horizon joint law
regardless of when the walk stops.  This section makes the stopping time
first-class and proves the two facts that formalize the first step of
"early stopping saves samples" being *vacuous at the accept-event level*:

* a verdict fired at index `k` reads only the first `k` paired samples
  (prefix-locality), and
* an early-stopping tester and its never-stopping full-draw reimplementation
  have identical acceptance probability,

so every full-length bound of rounds 4–6 constrains early-stopping strategies
verbatim.  What this does *not* analyze: the average number of samples an
early-stopping rule consumes (a copy-ledger quantity; research draft §5.6).
-/

omit [Fintype X] in
/-- Prefix-of-prefix coherence: restricting a length-`k` prefix to its first
`j ≤ k` entries is the same as restricting the original sequence directly to
length `j` (`Fin.castLE` composition) — the observation that makes
prefix-locality of the walk provable. -/
theorem seqPrefix_seqPrefix {n : ℕ} (x : Fin n → X) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ n) :
    seqPrefix (seqPrefix x k hk) j hjk
      = seqPrefix x j (Nat.le_trans hjk hk) := by
  funext i
  simp only [seqPrefix, Fin.castLE_castLE]

/-- **The stopping time of the adaptive walk**: the minimal prefix index at
which the early-verdict rule fires (`Fin.find?` over the horizon indices, i.e.
prefix lengths `k = 0, …, n − 1`); `none` means the walk never stops and the
fallback `final` decides on the full record. -/
def stoppingTime {n : ℕ} (R : AdaptiveTester X n) (x y : Fin n → X) :
    Option (Fin n) :=
  Fin.find? fun k : Fin n =>
    (R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
      (seqPrefix y k.val (Nat.le_of_lt k.isLt))).isSome

omit [Fintype X] in
/-- **The bridge from the stopping time to the round-6 walk**: binding the
early-verdict rule at the stopping time *is* the first-verdict walk (the shared
`Fin.find?`/`Fin.findSome?` spine — Batteries' `Fin.bind_find?_isSome`). -/
theorem firstVerdict_eq_bind_stoppingTime {n : ℕ} (R : AdaptiveTester X n)
    (x y : Fin n → X) :
    (stoppingTime R x y).bind (fun k : Fin n =>
      R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt)))
      = firstVerdict R x y :=
  Fin.bind_find?_isSome

omit [Fintype X] in
/-- The walk never stops exactly when no early verdict ever fires: the two
`none` characterizations (`find?` of `isSome`, and `findSome?`) agree. -/
theorem stoppingTime_eq_none_iff {n : ℕ} (R : AdaptiveTester X n)
    (x y : Fin n → X) :
    stoppingTime R x y = none ↔ firstVerdict R x y = none := by
  constructor
  · intro h
    have hf : ∀ k : Fin n, R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt)) = none := by
      intro k
      have hk := (Fin.find?_eq_none_iff.mp h) k
      cases hs : R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
          (seqPrefix y k.val (Nat.le_of_lt k.isLt)) with
      | none => rfl
      | some b => rw [hs] at hk; simp at hk
    exact Fin.findSome?_eq_none_iff.mpr hf
  · intro h
    have hf : ∀ k : Fin n, (R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt))).isSome = false := by
      intro k
      have hk := (Fin.findSome?_eq_none_iff.mp h) k
      simp [hk]
    exact Fin.find?_eq_none_iff.mpr hf

omit [Fintype X] in
/-- **The minimality specification of the stopping time**: `stoppingTime = some k`
exactly when the rule fires at `k` and has not fired at any earlier prefix
index — the formal counterpart of "first firing" (numerically checked, §7
round 7, check A1). -/
theorem stoppingTime_eq_some_iff {n : ℕ} (R : AdaptiveTester X n)
    (x y : Fin n → X) (k : Fin n) :
    stoppingTime R x y = some k ↔
      (R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt))).isSome ∧
      ∀ j : Fin n, j < k →
        R.step j.val (seqPrefix x j.val (Nat.le_of_lt j.isLt))
          (seqPrefix y j.val (Nat.le_of_lt j.isLt)) = none := by
  constructor
  · intro h
    obtain ⟨hk, hlt⟩ := Fin.find?_eq_some_iff.mp h
    refine ⟨hk, fun j hj => ?_⟩
    have hjf := hlt j hj
    cases hs : R.step j.val (seqPrefix x j.val (Nat.le_of_lt j.isLt))
        (seqPrefix y j.val (Nat.le_of_lt j.isLt)) with
    | none => rfl
    | some b => rw [hs] at hjf; simp at hjf
  · rintro ⟨hk, hlt⟩
    refine Fin.find?_eq_some_iff.mpr ⟨hk, fun j hj => ?_⟩
    have hjf := hlt j hj
    simp [hjf]

omit [Fintype X] in
/-- **The fired-verdict identity**: when the walk stops at `k`, its first
verdict is exactly the early verdict the rule outputs on the length-`k`
prefixes. -/
theorem firstVerdict_eq_step_at_stopping {n : ℕ} (R : AdaptiveTester X n)
    (x y : Fin n → X) {k : Fin n} (hk : stoppingTime R x y = some k) :
    firstVerdict R x y =
      R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt)) := by
  rw [← firstVerdict_eq_bind_stoppingTime R x y, hk]
  rfl

omit [Fintype X] in
/-- **Early stopping is prefix-local.**  If the walk stops at index `k` on the
observed pair `(x, y)`, then the stopping index and the verdict depend only on
the first `k` paired samples: any continuation `(x', y')` agreeing with `(x, y)`
up to index `k` stops at the *same* index with the *same* verdict — the
fallback `final` is never consulted, so the untouched coordinates of `x, y`
cannot influence the decision.  (Numerically checked, §7 round 7, check A2.) -/
theorem stoppingTime_prefix_determined {n : ℕ} (R : AdaptiveTester X n)
    (x y x' y' : Fin n → X) {k : Fin n}
    (hk : stoppingTime R x y = some k)
    (hx : seqPrefix x k.val (Nat.le_of_lt k.isLt)
      = seqPrefix x' k.val (Nat.le_of_lt k.isLt))
    (hy : seqPrefix y k.val (Nat.le_of_lt k.isLt)
      = seqPrefix y' k.val (Nat.le_of_lt k.isLt)) :
    stoppingTime R x' y' = some k ∧ inducedAccept R x' y' = inducedAccept R x y := by
  -- the rule at any index `j ≤ k` cannot distinguish (x, y) from (x', y'):
  -- it only sees the length-`j` prefixes, which agree because they are
  -- prefixes of the agreeing length-`k` prefixes
  have hagree : ∀ j : Fin n, j ≤ k →
      R.step j.val (seqPrefix x j.val (Nat.le_of_lt j.isLt))
          (seqPrefix y j.val (Nat.le_of_lt j.isLt))
        = R.step j.val (seqPrefix x' j.val (Nat.le_of_lt j.isLt))
          (seqPrefix y' j.val (Nat.le_of_lt j.isLt)) := by
    intro j hj
    have hjk : j.val ≤ k.val := Fin.le_def.mp hj
    have hxj : seqPrefix x j.val (Nat.le_of_lt j.isLt)
        = seqPrefix x' j.val (Nat.le_of_lt j.isLt) :=
      calc seqPrefix x j.val (Nat.le_of_lt j.isLt)
          = seqPrefix (seqPrefix x k.val (Nat.le_of_lt k.isLt)) j.val hjk :=
            (seqPrefix_seqPrefix x hjk (Nat.le_of_lt k.isLt)).symm
        _ = seqPrefix (seqPrefix x' k.val (Nat.le_of_lt k.isLt)) j.val hjk := by
            rw [hx]
        _ = seqPrefix x' j.val (Nat.le_of_lt j.isLt) :=
            seqPrefix_seqPrefix x' hjk (Nat.le_of_lt k.isLt)
    have hyj : seqPrefix y j.val (Nat.le_of_lt j.isLt)
        = seqPrefix y' j.val (Nat.le_of_lt j.isLt) :=
      calc seqPrefix y j.val (Nat.le_of_lt j.isLt)
          = seqPrefix (seqPrefix y k.val (Nat.le_of_lt k.isLt)) j.val hjk :=
            (seqPrefix_seqPrefix y hjk (Nat.le_of_lt k.isLt)).symm
        _ = seqPrefix (seqPrefix y' k.val (Nat.le_of_lt k.isLt)) j.val hjk := by
            rw [hy]
        _ = seqPrefix y' j.val (Nat.le_of_lt j.isLt) :=
            seqPrefix_seqPrefix y' hjk (Nat.le_of_lt k.isLt)
    rw [hxj, hyj]
  -- the (x, y) walk fires at k and not before (minimality)
  obtain ⟨hfire, hbefore⟩ := (stoppingTime_eq_some_iff R x y k).mp hk
  -- the rule at k itself cannot distinguish the two pairs
  have hagreek : R.step k.val (seqPrefix x k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y k.val (Nat.le_of_lt k.isLt))
      = R.step k.val (seqPrefix x' k.val (Nat.le_of_lt k.isLt))
        (seqPrefix y' k.val (Nat.le_of_lt k.isLt)) :=
    hagree k (Nat.le_refl _)
  -- so the (x', y') walk fires at k and not before: prefix-locality
  have hfire' : (R.step k.val (seqPrefix x' k.val (Nat.le_of_lt k.isLt))
      (seqPrefix y' k.val (Nat.le_of_lt k.isLt))).isSome := by
    rw [← hagreek]
    exact hfire
  have hbefore' : ∀ j : Fin n, j < k →
      R.step j.val (seqPrefix x' j.val (Nat.le_of_lt j.isLt))
        (seqPrefix y' j.val (Nat.le_of_lt j.isLt)) = none := by
    intro j hj
    rw [← hagree j (Fin.le_of_lt hj)]
    exact hbefore j hj
  have hk' : stoppingTime R x' y' = some k :=
    (stoppingTime_eq_some_iff R x' y' k).mpr ⟨hfire', hbefore'⟩
  refine ⟨hk', ?_⟩
  -- the two first verdicts are the same early verdict, so the two induced
  -- accept rules agree — the fallback never matters because the verdict fired
  rw [show inducedAccept R x y = (firstVerdict R x y).getD (R.final x y) from rfl,
    show inducedAccept R x' y' = (firstVerdict R x' y').getD (R.final x' y') from rfl,
    firstVerdict_eq_step_at_stopping R x y hk,
    firstVerdict_eq_step_at_stopping R x' y' hk', hagreek]
  cases hs : R.step k.val (seqPrefix x' k.val (Nat.le_of_lt k.isLt))
      (seqPrefix y' k.val (Nat.le_of_lt k.isLt)) with
  | none => rw [hs] at hfire'; simp at hfire'
  | some b => rfl

/-- **Early stopping does not change the full-length acceptance probability.**
An adaptive tester — whose rule may stop and verdict after only `k ≪ n` paired
samples — and its never-stopping reimplementation (draw all `n` paired samples,
then decide by the induced accept rule) have identical acceptance probability
on every distribution pair: early stopping changes the *computation path*
(which samples are read), never the *accept event*, whose probability is
evaluated under the full-horizon joint law.  Consequently every full-length
bound — `acceptProbA_gap_le`, `adaptiveTesterGap_hard_pair_linear`, … —
constrains early-stopping strategies verbatim.  Honest scope: this is the
accept-probability level; the *average-sample* savings of an early-stopping
rule (a copy-ledger quantity `E[stoppingTime]` traded against confidence) is
not analyzed here (research draft §5.6/§8.14). -/
theorem acceptProbA_earlyStop_eq_fullLength (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbA p q n R = acceptProbA p q n (ofNonadaptive (inducedAccept R)) := by
  rw [acceptProbA_eq_acceptProbN p q n R, acceptProbA_eq_acceptProbN p q n
    (ofNonadaptive (inducedAccept R)), inducedAccept_ofNonadaptive]

end EarlyStopping

section AdaptiveGap

variable {X : Type*} [Fintype X] [DecidableEq X]

/-!
### Adaptivity does not help
-/

omit [DecidableEq X] in
/-- **Adaptive testers obey the tight half-TV bound.**  Every adaptive
tester's acceptance gap between the `H₀` pair `(p, p)` and the pair `(p, q)`
is at most half the TV distance of the independent joint laws — round 5's
`acceptProbN_gap_le_half_tvDist` applied to the induced accept rule through
the definitional bridge. -/
theorem acceptProbA_gap_le_half_tvDist (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbA p p n R - acceptProbA p q n R
      ≤ (1 / 2) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
  rw [acceptProbA_eq_acceptProbN p p n R, acceptProbA_eq_acceptProbN p q n R]
  exact acceptProbN_gap_le_half_tvDist p q n (inducedAccept R)

/-- The shared algebraic link for the geometric bound: half the TV distance of
the independent joint laws collapses (product subadditivity cancels the common
`pⁿ` margin) to half the TV distance of the sequence laws, which the
sequence-type Fuchs–van de Graaf bound caps at `√(1 − B(p,q)^{2n})`. -/
theorem half_tvJoint_le_sqrt (p q : ProbDistribution X) (n : ℕ) :
    (1 / 2) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
        (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n))
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  have hj : tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
        (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n))
      ≤ tvDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) := by
    refine le_trans
      (tvDist_prodDist_le (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) ?_
    rw [tvDist_self, zero_add]
  refine le_trans (mul_le_mul_of_nonneg_left hj (by norm_num)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (tvDist_seqDist_le p q n)
      (by norm_num)) ?_
  have hfin : (1 / 2 : ℝ) * (2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))
      ^ (2 * n))) = Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))
      ^ (2 * n)) := by
    ring
  rw [hfin]

/-- **The sharp nonadaptive bound.**  Every nonadaptive N-copy tester's
acceptance gap is at most `√(1 − B(p,q)^{2n})` — round 4's
`acceptProbN_gap_le` improved by the factor 2 through round 5's half-TV
bound (the tightness of round 5 shows the lost factor 2 was real). -/
theorem acceptProbN_gap_le_sqrt (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p p n T - acceptProbN p q n T
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) :=
  (acceptProbN_gap_le_half_tvDist p q n T).trans (half_tvJoint_le_sqrt p q n)

/-- **Adaptivity does not improve the geometric bound.**  Every adaptive
tester's acceptance gap between `H₀` and the pair `(p, q)` is at most
`√(1 − B(p,q)^{2n})` — the same geometric Bhattacharyya decay bound as the
nonadaptive class (`acceptProbN_gap_le_sqrt`), attained through the induced
accept rule.  Honest scope: no-help at the accept-event level at fixed
horizon `n`; early-stopping sample savings, randomized rules and adaptive
stream scheduling are not analyzed (research draft §8). -/
theorem acceptProbA_gap_le (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbA p p n R - acceptProbA p q n R
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) :=
  (acceptProbA_gap_le_half_tvDist p q n R).trans (half_tvJoint_le_sqrt p q n)

/-!
### Explicit algebraic copy-complexity corollaries
-/

/-- Elementary monotonicity of real powers: `0 ≤ a ≤ b` implies
`a ^ m ≤ b ^ m`, by induction on the exponent (`pow_succ` step: grow the
nonnegative factor on both sides).  Proved inline because the pinned tree's
`pow_le_pow_left'` route goes through an unbundled-covariant instance not
available in this module's imports. -/
theorem pow_le_pow_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    a ^ m ≤ b ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hb : 0 ≤ b := le_trans ha hab
    calc a ^ (m + 1) = a ^ m * a := pow_succ a m
      _ ≤ b ^ m * a := mul_le_mul_of_nonneg_right ih ha
      _ ≤ b ^ m * b := mul_le_mul_of_nonneg_left hab (pow_nonneg hb m)
      _ = b ^ (m + 1) := (pow_succ b m).symm

/-- **The sharp copy-complexity seed (exponent form).**  If any nonadaptive
tester accepts `H₀` with probability `≥ c` and accepts the pair `(p, q)` with
probability `≤ 1 − c` (`c ≥ 1/2`), then `B(p,q)^{2n} ≤ 1 − (2c−1)²` — round
4's `testerGap_copyComplexity_seed` with the constant improved from `4` to
`1` (numerically tight: the Pythagorean family at `n = 1` attains equality
through the threshold tester at the best feasible `c`). -/
theorem testerGap_pow_sharp (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) {c : ℝ} (hc : 1 / 2 ≤ c)
    (h0 : c ≤ acceptProbN p p n T) (h1 : acceptProbN p q n T ≤ 1 - c) :
    (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) ≤ 1 - (2 * c - 1) ^ 2 := by
  have hgap : 2 * c - 1 ≤ acceptProbN p p n T - acceptProbN p q n T := by linarith
  have hnn : 0 ≤ 2 * c - 1 := by linarith
  have hchain : 2 * c - 1
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) :=
    hgap.trans (acceptProbN_gap_le_sqrt p q n T)
  have hBge : 0 ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) :=
    Finset.sum_nonneg fun z _ ↦ Real.sqrt_nonneg _
  have hBle : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ≤ 1 :=
    Qatlib.Concepts.MixedFidelity.FidelityMetric.bhattacharyya_le_one p q
  have hu : 0 ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) := by
    have hs : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) ≤ 1 :=
      pow_le_one₀ hBge hBle
    linarith
  have hsq : (2 * c - 1) ^ 2
      ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) := by
    rw [pow_two, ← Real.sq_sqrt hu, pow_two]
    exact mul_self_le_mul_self hnn hchain
  linarith

/-- **The explicit linear n-bound (copy complexity).**  If a *δ-hard* pair —
one whose Bhattacharyya coefficient is at least `1 − δ`, i.e. at most
`δ`-separated — is distinguished at level `c ≥ 1/2`, then
`(2c−1)² ≤ 2 n δ`, i.e. `n ≥ (2c−1)² / (2δ)`: the algebraic form of the
copy-complexity lower bound `n = Ω(1/δ)` at constant confidence.  The chain:
the sharp seed gives `(2c−1)² ≤ 1 − B^{2n}`; hardness `1 − δ ≤ B` raises
`B^{2n}` above `(1 − δ)^{2n}` (`pow_le_pow_of_nonneg_le`); Bernoulli's inequality
(`one_add_mul_le_pow`) gives `1 − 2nδ ≤ (1 − δ)^{2n}`.  The hypothesis is
deliberately the *hardness* side `1 − δ ≤ B`: the H₁ promise `B ≤ 1 − ε`
alone implies nothing (an easy pair needs no copies), and the honest
instantiation is the H₁ *boundary* pair `B = 1 − ε`, where `δ = ε`
(numerical counterexample to the memo's literal chain in the research draft
§7). -/
theorem testerGap_hard_pair_linear (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) {δ c : ℝ} (hδ : δ ≤ 1)
    (hB : 1 - δ ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
    (hc : 1 / 2 ≤ c) (h0 : c ≤ acceptProbN p p n T)
    (h1 : acceptProbN p q n T ≤ 1 - c) :
    (2 * c - 1) ^ 2 ≤ 2 * n * δ := by
  have hBge : 0 ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) :=
    Finset.sum_nonneg fun z _ ↦ Real.sqrt_nonneg _
  have hsharp := testerGap_pow_sharp p q n T hc h0 h1
  have hmono : (1 - δ) ^ (2 * n)
      ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) :=
    pow_le_pow_of_nonneg_le (by linarith : (0 : ℝ) ≤ 1 - δ) hB (2 * n)
  have hbern : (1 : ℝ) - ((2 * n : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (2 * n) := by
    have h := one_add_mul_le_pow (a := -(δ : ℝ))
      (by linarith : (-2 : ℝ) ≤ -δ) (2 * n)
    rw [← sub_eq_add_neg] at h
    linarith
  have hfin : ((2 * n : ℕ) : ℝ) * δ = 2 * n * δ := by
    push_cast
    ring
  linarith

/-- **The adaptive twin of the linear n-bound.**  Adaptivity does not improve
the explicit copy-complexity lower bound either: a δ-hard pair distinguished
at level `c ≥ 1/2` by an *adaptive* tester still forces
`(2c−1)² ≤ 2 n δ`, through the definitional bridge to the induced accept
rule. -/
theorem adaptiveTesterGap_hard_pair_linear (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) {δ c : ℝ} (hδ : δ ≤ 1)
    (hB : 1 - δ ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
    (hc : 1 / 2 ≤ c) (h0 : c ≤ acceptProbA p p n R)
    (h1 : acceptProbA p q n R ≤ 1 - c) :
    (2 * c - 1) ^ 2 ≤ 2 * n * δ := by
  rw [acceptProbA_eq_acceptProbN p p n R] at h0
  rw [acceptProbA_eq_acceptProbN p q n R] at h1
  exact testerGap_hard_pair_linear p q n (inducedAccept R) hδ hB hc h0 h1

/-- **The horizon reading of the linear n-bound (early stopping included).**
If a δ-hard pair is distinguished at level `c ≥ 1/2` by an adaptive tester —
correctness in the `acceptProbA` sense, i.e. under the *full-length* joint law —
and `δ > 0`, then the horizon itself satisfies `n ≥ (2c−1)² / (2δ)`.  The
stopping time may be smaller than `n` on every realized run; by
`acceptProbA_earlyStop_eq_fullLength` that saves *samples read*, never
horizon: the acceptance probability the bound consumes is the full-length one,
so early stopping cannot shrink the necessary horizon. -/
theorem adaptiveTesterGap_hard_pair_horizon (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) {δ c : ℝ} (hδ : δ ≤ 1) (hδpos : 0 < δ)
    (hB : 1 - δ ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
    (hc : 1 / 2 ≤ c) (h0 : c ≤ acceptProbA p p n R)
    (h1 : acceptProbA p q n R ≤ 1 - c) :
    (2 * c - 1) ^ 2 / (2 * δ) ≤ (n : ℝ) := by
  have hlin := adaptiveTesterGap_hard_pair_linear p q n R hδ hB hc h0 h1
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * δ)]
  linarith

end AdaptiveGap

section Randomized

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Type*} [Fintype S]

/-!
### Randomized (seed-mixture) testers do not improve any bound

A randomized tester is a deterministic tester with a seed: a seed law `w`
selects a deterministic component before any sample is drawn (the classical
counterpart of the frozen `AdaptiveTest26` vocabulary's
`RandomizedNonAdaptiveStrategy` — shared classical randomness).  The acceptance
probability is the seed average of the components'; because the gap is *linear*
in the tester, the mixture's gap is the mixture of the gaps, and an average
cannot exceed the sup of its components (`mixture_le`) — so every deterministic
tester bound transfers verbatim.  The same collapse carries to seeded adaptive
testers through the induced-accept bridge, closing the strongest classical
randomized class (§7 round 7 checks B1–B4; numerics first, as always).
-/

/-- A **randomized (seed-mixture) N-copy classical tester**: a seed-indexed
family of deterministic testers.  Paired with a seed law `w : ProbDistribution
S` (drawn before any sample is consumed), this is the classical-distribution
reading of the frozen vocabulary's `RandomizedNonAdaptiveStrategy`. -/
abbrev RandTester (X : Type*) (n : ℕ) (S : Type*) : Type _ :=
  S → NCopyClassicalTester X n

/-- Acceptance probability of a randomized tester on the distribution pair
`(p, q)`: the seed-average of its components' acceptance probabilities (the
frozen vocabulary's `randomizedAcceptProb`, at the classical distribution
level). -/
def acceptProbRand (w : ProbDistribution S) (p q : ProbDistribution X) (n : ℕ)
    (T : RandTester X n S) : ℝ :=
  ∑ s, (w s : ℝ) * acceptProbN p q n (T s)

/-- **The mixture bound (linear exchange).**  If every seed's value `f s` is at
most `b`, then the `w`-weighted average of the `f s` is at most `b`: the only
property of the seed law used is nonnegative weights summing to one — an
average cannot exceed the sup of its components. -/
theorem mixture_le (w : ProbDistribution S) {f : S → ℝ} {b : ℝ}
    (hb : ∀ s, f s ≤ b) :
    ∑ s, (w s : ℝ) * f s ≤ b := by
  calc ∑ s, (w s : ℝ) * f s
      ≤ ∑ s, (w s : ℝ) * b :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hb s) (Prob.zero_le_coe)
    _ = (∑ s, (w s : ℝ)) * b := by rw [Finset.sum_mul]
    _ = 1 * b := by rw [w.normalized]
    _ = b := by norm_num

omit [DecidableEq X] in
/-- **The gap of a randomized tester is the seed-average of its components'
gaps** — exact linearity of the acceptance probability in the tester (linear
exchange; §7 round 7 check B1). -/
theorem acceptProbRand_gap_eq (w : ProbDistribution S) (p q : ProbDistribution X)
    (n : ℕ) (T : RandTester X n S) :
    acceptProbRand w p p n T - acceptProbRand w p q n T
      = ∑ s, (w s : ℝ) * (acceptProbN p p n (T s) - acceptProbN p q n (T s)) := by
  simp only [acceptProbRand, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq X] in
/-- **Randomization does not improve the tight half-TV bound.**  Every
randomized tester's acceptance gap between the `H₀` pair and `(p, q)` is at
most half the TV distance of the joint laws: the gap is a seed-average of
deterministic gaps, each of which obeys round 5's tight bound, and an average
cannot exceed the sup. -/
theorem acceptProbRand_gap_le_half_tvDist (w : ProbDistribution S)
    (p q : ProbDistribution X) (n : ℕ) (T : RandTester X n S) :
    acceptProbRand w p p n T - acceptProbRand w p q n T
      ≤ (1 / 2) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
  rw [acceptProbRand_gap_eq]
  exact mixture_le w fun s ↦ acceptProbN_gap_le_half_tvDist p q n (T s)

/-- **Randomization does not improve the geometric bound.**  Every randomized
tester's acceptance gap between the `H₀` pair and `(p, q)` is at most
`√(1 − B(p,q)^{2n})` — the same geometric Bhattacharyya decay bound as the
deterministic (adaptive or not) classes: the gap is a seed-average of
deterministic gaps (`acceptProbRand_gap_eq`), each obeys
`acceptProbN_gap_le_sqrt`, and an average cannot exceed the sup
(`mixture_le`).  (§7 round 7 checks B2/B3.) -/
theorem acceptProbRand_gap_le_sqrt (w : ProbDistribution S)
    (p q : ProbDistribution X) (n : ℕ) (T : RandTester X n S) :
    acceptProbRand w p p n T - acceptProbRand w p q n T
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  rw [acceptProbRand_gap_eq]
  exact mixture_le w fun s ↦ acceptProbN_gap_le_sqrt p q n (T s)

/-- A **randomized adaptive tester**: a seed-indexed family of adaptive
testers (the seed drawn before any sample is consumed). -/
abbrev RandAdaptiveTester (X : Type*) (n : ℕ) (S : Type*) : Type _ :=
  S → AdaptiveTester X n

/-- Acceptance probability of a randomized adaptive tester: the seed-average
of the components' `acceptProbA`s. -/
def acceptProbRandA (w : ProbDistribution S) (p q : ProbDistribution X) (n : ℕ)
    (R : RandAdaptiveTester X n S) : ℝ :=
  ∑ s, (w s : ℝ) * acceptProbA p q n (R s)

omit [DecidableEq X] in
/-- **The bridge: a randomized adaptive tester *is* a randomized nonadaptive
tester** — seedwise through the induced accept rule, by the round-6
definitional bridge (§7 round 7 check B4). -/
theorem acceptProbRandA_eq (w : ProbDistribution S) (p q : ProbDistribution X)
    (n : ℕ) (R : RandAdaptiveTester X n S) :
    acceptProbRandA w p q n R
      = acceptProbRand w p q n (fun s ↦ inducedAccept (R s)) := by
  simp only [acceptProbRandA, acceptProbRand, acceptProbA_eq_acceptProbN]

/-- **Randomization does not help the adaptive class either.**  Every seeded
adaptive tester family's acceptance gap is at most `√(1 − B(p,q)^{2n})`:
through the bridge, the randomized adaptive class collapses into the
randomized nonadaptive one, whose gap is a seed-average of deterministic gaps. -/
theorem acceptProbRandA_gap_le_sqrt (w : ProbDistribution S)
    (p q : ProbDistribution X) (n : ℕ) (R : RandAdaptiveTester X n S) :
    acceptProbRandA w p p n R - acceptProbRandA w p q n R
      ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  rw [acceptProbRandA_eq, acceptProbRandA_eq, acceptProbRand_gap_eq]
  exact mixture_le w fun s ↦ acceptProbN_gap_le_sqrt p q n (inducedAccept (R s))

/-- **The shared algebraic tail of the linear n-bounds**: any quantity `t ≥ 0`
capped by `√(1 − B^{2n})` on a δ-hard pair (`1 − δ ≤ B(p,q)`) satisfies
`t² ≤ 2nδ`.  Chain: the cap squares to `t² ≤ 1 − B^{2n}` (as in
`testerGap_pow_sharp`); hardness raises `B^{2n}` above `(1 − δ)^{2n}`
(`pow_le_pow_of_nonneg_le`); Bernoulli (`one_add_mul_le_pow`) caps
`(1 − δ)^{2n}` below by `1 − 2nδ`. -/
theorem cap_sqrt_hard_pair_linear (p q : ProbDistribution X) (n : ℕ)
    {δ t : ℝ} (hδ : δ ≤ 1)
    (hB : 1 - δ ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
    (hnn : 0 ≤ t)
    (hcap : t ≤ Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))
      ^ (2 * n))) :
    t ^ 2 ≤ 2 * n * δ := by
  have hBge : 0 ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) :=
    Finset.sum_nonneg fun z _ ↦ Real.sqrt_nonneg _
  have hBle : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ≤ 1 :=
    Qatlib.Concepts.MixedFidelity.FidelityMetric.bhattacharyya_le_one p q
  have hu : 0 ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) := by
    have hs : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) ≤ 1 :=
      pow_le_one₀ hBge hBle
    linarith
  have hsq : t ^ 2
      ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) := by
    rw [pow_two, ← Real.sq_sqrt hu, pow_two]
    exact mul_self_le_mul_self hnn hcap
  have hmono : (1 - δ) ^ (2 * n)
      ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) :=
    pow_le_pow_of_nonneg_le (by linarith : (0 : ℝ) ≤ 1 - δ) hB (2 * n)
  have hbern : (1 : ℝ) - ((2 * n : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (2 * n) := by
    have h := one_add_mul_le_pow (a := -(δ : ℝ))
      (by linarith : (-2 : ℝ) ≤ -δ) (2 * n)
    rw [← sub_eq_add_neg] at h
    linarith
  have hfin : ((2 * n : ℕ) : ℝ) * δ = 2 * n * δ := by
    push_cast
    ring
  linarith

/-- **Randomization does not improve the linear n-bound either.**  A δ-hard
pair distinguished at level `c ≥ 1/2` by a *randomized adaptive* strategy (the
strongest classical class: seeded, adaptive, early-stopping) still forces
`(2c−1)² ≤ 2nδ`: the mixture's gap is a seed-average of deterministic adaptive
gaps, capped by the geometric bound, and the shared algebraic tail applies. -/
theorem randAdaptiveTesterGap_hard_pair_linear (w : ProbDistribution S)
    (p q : ProbDistribution X) (n : ℕ) (R : RandAdaptiveTester X n S)
    {δ c : ℝ} (hδ : δ ≤ 1)
    (hB : 1 - δ ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
    (hc : 1 / 2 ≤ c) (h0 : c ≤ acceptProbRandA w p p n R)
    (h1 : acceptProbRandA w p q n R ≤ 1 - c) :
    (2 * c - 1) ^ 2 ≤ 2 * n * δ := by
  have hgap : 2 * c - 1
      ≤ acceptProbRandA w p p n R - acceptProbRandA w p q n R := by linarith
  exact cap_sqrt_hard_pair_linear p q n hδ hB (by linarith)
    (hgap.trans (acceptProbRandA_gap_le_sqrt w p q n R))

end Randomized

end Qatlib.FidelityTestingAdaptivity
