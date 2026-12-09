import QuantumInformationStructures.FidelityTestingAdaptivity.NCopy
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalCopies
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalStates


/-!
# Classical Fuchs–van de Graaf chain, tester gap and tightness (S4-OPEN-F10)

This module adds the **classical gap layer** to the fidelity-testing line: the
Fuchs–van de Graaf inequality for distributions, proved by a purely classical
Cauchy–Schwarz route, and the tester gap bounds it yields for the N-copy
classical model of `NCopy.lean`.  The pinned Physlib's `sorryful` fidelity DPI
and its TODO Fuchs–van de Graaf pair (both quantum statements) are *not*
consumed and *not* imitated: every inequality here is an elementary classical
fact about `ProbDistribution`s, proved from scratch in this module.

* `tvDist p q = ∑ x, |p x − q x|` — the (undivided) total-variation/L1 distance,
  i.e. twice the statistical distance; stated undivided so the Fuchs–van de
  Graaf upper bound reads `tvDist p q ≤ 2 * √(1 − B²)`.  `tvDist_self` is the
  degenerate base case.
* `sum_sqrt_sub_sq_eq`, `sum_sqrt_add_sq_eq` — the two variance identities
  `∑ (√p − √q)² = 2 − 2 B` and `∑ (√p + √q)² = 2 + 2 B` (normalization plus the
  entrywise `√p * √q = √(p q)`).
* `tvDist_le_two_sqrt_one_sub_sq` — the **classical Fuchs–van de Graaf upper
  bound**: pointwise `|p − q| = |(√p − √q)(√p + √q)|`, then
  `Real.sum_mul_le_sqrt_mul_sqrt` (Cauchy–Schwarz for `Finset` sums in `ℝ`)
  bounds `tvDist` by `√(2 − 2B) * √(2 + 2B) = 2 √(1 − B²)`.
* `prodDist r s` — the independent-coupling law of two distributions on the
  pair type, with normalization via `Fintype.sum_prod_type` and
  `Finset.sum_mul_sum`; `tvDist_prodDist_le` is the **subadditivity of TV under
  products** (`tvDist (r ⊗ s) (r' ⊗ s') ≤ tvDist r r' + tvDist s s'`, by the
  elementary split `|x u − y v| ≤ |x − y| u + y |u − v|`).
* `acceptProbN_eq_sum_prodDist` — the acceptance probability of an N-copy
  classical tester is a single sum against the independent joint law
  `seqDist p n ⊗ seqDist q n` on the pair-of-sequences type.
* `acceptProbN_gap_le_tvDist`, `acceptProbN_gap_le` — the **tester gap
  bound**: every nonadaptive N-copy classical tester has
  `acceptProbN p p n T − acceptProbN p q n T ≤ tvDist (pⁿ ⊗ pⁿ) (pⁿ ⊗ qⁿ)`,
  which chains through subadditivity, the sequence-type Fuchs–van de Graaf
  bound and the round-3 Bhattacharyya product law into
  `≤ 2 * √(1 − B(p,q)^{2n})` (`tvDist_seqDist_le` is the middle link).
* `testerGap_copyComplexity_seed` — the algebraic **copy-complexity seed**: a
  tester accepting `H₀` with probability `≥ c` and the `H₁` regime
  `B(p,q) ≤ 1 − ε` with probability `≤ 1 − c` (for `c ≥ 1/2`) must satisfy
  `(2c − 1)² ≤ 4 (1 − B(p,q)^{2n})` — the algebraic form of "c close to 1
  forces n ≳ log(1/ε)/log(1/B(p,q))"; the logarithmic reading stays in the
  research draft.

Round 5 adds the **lower FvdG direction and tightness layer**:

* `posSum p q` and `tvDist_eq_two_mul_posSum` — the **positive-part
  decomposition**: `tvDist p q = 2 * posSum p q`, the total excess of `p` over
  `q` on `{x | q x < p x}`; pointwise `|t| = 2·max(t,0) − t` plus
  normalization (`sum_coe_sub_eq_zero`) cancels the linear total.
* `two_mul_one_sub_bhattacharyya_le_tvDist` — the **classical Fuchs–van de
  Graaf lower deviation form** `2 (1 − B) ≤ tvDist p q` (`1 − B` is the total
  of `√p (√p − √q)` by `one_sub_bhattacharyya_eq`; on the positive set each
  term is at most `(√p + √q)(√p − √q) = p − q`, on the complement it is
  nonpositive).  `classical_fvdG_two_sided` composes both directions into
  `2 (1 − B) ≤ tvDist ≤ 2 √(1 − B²)`.
* `boolGap_le_posSum`, `boolGap_threshold_eq_posSum` — **threshold-test
  tightness**: no Boolean test's expectation gap exceeds the positive part,
  and the threshold test `x ↦ decide (q x < p x)` attains it exactly.
* `acceptProbN_gap_le_half_tvDist`,
  `exists_NCopyClassicalTester_eq_half_tvDist` — the paired N-copy
  consequences: every nonadaptive tester's acceptance gap is at most *half*
  the TV distance of the joint laws (improving round 4's
  `acceptProbN_gap_le_tvDist` by the factor 2), and a threshold tester
  attains that half exactly.

Round 10 adds the **exact product-collapse layer** (the eefa60aa legacy lemma,
pinned): `tvDist_prodDist_left_eq` / `tvDist_prodDist_right_eq` — when two
product laws share a factor, their TV distance is *exactly* the TV distance of
the two other factors (no triangle loss on the shared margin), upgrading
round 4's subadditivity to an equality on the shared-factor fibers.  The
coupled consumer is `Coupled.lean`'s `tvDist_coupledLaw_le_mixture`.

The chain deliberately stops at the classical layer: no `MState` other than
through the already-established round-2/3 connections, no channel, no
substitute for the upstream quantum DPI / Fuchs–van de Graaf gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.FidelityTestingAdaptivity

open scoped BigOperators

section ClassicalGap

variable {X : Type*} [Fintype X] [DecidableEq X]

/-!
### The (undivided) total-variation distance
-/

omit [DecidableEq X] in
/-- The undivided total-variation (L1) distance of two distributions:
`tvDist p q = ∑ x, |p x − q x|`, i.e. *twice* the statistical distance.  The
undivided convention is chosen so the classical Fuchs–van de Graaf bound reads
`tvDist p q ≤ 2 * √(1 − B²)` with no factor of `2⁻¹` in the statement. -/
def tvDist (p q : ProbDistribution X) : ℝ := ∑ x, |(p x : ℝ) - (q x : ℝ)|

omit [DecidableEq X] in
/-- The distance of a distribution to itself vanishes: the degenerate base case
of the TV layer. -/
theorem tvDist_self (p : ProbDistribution X) : tvDist p p = 0 := by
  simp [tvDist, sub_self]

/-!
### The classical Fuchs–van de Graaf upper bound
-/

omit [DecidableEq X] in
/-- The first variance identity: the entrywise squared gap of the square roots
sums to `2 − 2 B`, where `B` is the Bhattacharyya coefficient —
normalization (`∑ p = ∑ q = 1`) plus the entrywise identification
`√p * √q = √(p q)`. -/
theorem sum_sqrt_sub_sq_eq (p q : ProbDistribution X) :
    (∑ x, (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) ^ 2)
      = 2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
  have hpt : ∀ x : X, (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) ^ 2
      = (p x : ℝ) + (q x : ℝ)
        - 2 * Real.sqrt ((p x : ℝ) * (q x : ℝ)) := by
    intro x
    have hp : Real.sqrt ((p x : ℝ)) * Real.sqrt ((p x : ℝ)) = (p x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hq : Real.sqrt ((q x : ℝ)) * Real.sqrt ((q x : ℝ)) = (q x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hmul : Real.sqrt ((p x : ℝ)) * Real.sqrt ((q x : ℝ))
        = Real.sqrt ((p x : ℝ) * (q x : ℝ)) :=
      (Real.sqrt_mul (Prob.zero_le_coe) _).symm
    linear_combination hp - 2 * hmul + hq
  calc (∑ x, (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) ^ 2)
      = ∑ x, ((p x : ℝ) + (q x : ℝ)
          - 2 * Real.sqrt ((p x : ℝ) * (q x : ℝ))) :=
        Finset.sum_congr rfl fun x _ ↦ hpt x
    _ = (∑ x, (p x : ℝ)) + (∑ x, (q x : ℝ))
          - 2 * (∑ x, Real.sqrt ((p x : ℝ) * (q x : ℝ))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 + 1 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
        rw [p.normalized, q.normalized]
    _ = 2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by ring

omit [DecidableEq X] in
/-- The second variance identity: the entrywise squared sum of the square roots
sums to `2 + 2 B` — the companion of `sum_sqrt_sub_sq_eq` used on the other
factor of the Cauchy–Schwarz bound. -/
theorem sum_sqrt_add_sq_eq (p q : ProbDistribution X) :
    (∑ x, (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))) ^ 2)
      = 2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
  have hpt : ∀ x : X, (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))) ^ 2
      = (p x : ℝ) + (q x : ℝ)
        + 2 * Real.sqrt ((p x : ℝ) * (q x : ℝ)) := by
    intro x
    have hp : Real.sqrt ((p x : ℝ)) * Real.sqrt ((p x : ℝ)) = (p x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hq : Real.sqrt ((q x : ℝ)) * Real.sqrt ((q x : ℝ)) = (q x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hmul : Real.sqrt ((p x : ℝ)) * Real.sqrt ((q x : ℝ))
        = Real.sqrt ((p x : ℝ) * (q x : ℝ)) :=
      (Real.sqrt_mul (Prob.zero_le_coe) _).symm
    linear_combination hp + 2 * hmul + hq
  calc (∑ x, (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))) ^ 2)
      = ∑ x, ((p x : ℝ) + (q x : ℝ)
          + 2 * Real.sqrt ((p x : ℝ) * (q x : ℝ))) :=
        Finset.sum_congr rfl fun x _ ↦ hpt x
    _ = (∑ x, (p x : ℝ)) + (∑ x, (q x : ℝ))
          + 2 * (∑ x, Real.sqrt ((p x : ℝ) * (q x : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 + 1 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
        rw [p.normalized, q.normalized]
    _ = 2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by ring

/-- **Classical Fuchs–van de Graaf inequality (upper deviation form).**  The
undivided total-variation distance of two distributions is at most
`2 * √(1 − B²)`, where `B` is their Bhattacharyya coefficient.  Purely classical
Cauchy–Schwarz route (this is *not* the pinned Physlib's TODO quantum
Fuchs–van de Graaf pair, and consumes nothing upstream): pointwise
`|p − q| = |(√p − √q)(√p + √q)|`, Cauchy–Schwarz for `Finset` sums
(`Real.sum_mul_le_sqrt_mul_sqrt`) gives
`tvDist ≤ √(∑(√p − √q)²) * √(∑(√p + √q)²) = √(2 − 2B) * √(2 + 2B)`, and the
two factors multiply to `2 √(1 − B²)` (`B ≤ 1` is round-2
`bhattacharyya_le_one`). -/
theorem tvDist_le_two_sqrt_one_sub_sq (p q : ProbDistribution X) :
    tvDist p q
      ≤ 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2) := by
  have hkey : ∀ x : X, |(p x : ℝ) - (q x : ℝ)|
      = |Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))|
        * |Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))| := by
    intro x
    have hp : Real.sqrt ((p x : ℝ)) * Real.sqrt ((p x : ℝ)) = (p x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hq : Real.sqrt ((q x : ℝ)) * Real.sqrt ((q x : ℝ)) = (q x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have e : (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)))
        * (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ)))
        = (p x : ℝ) - (q x : ℝ) := by
      linear_combination hp - hq
    rw [← e, abs_mul]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ)
    (fun x ↦ |Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))|)
    (fun x ↦ |Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))|)
  rw [Finset.sum_congr rfl fun x _ ↦ (hkey x).symm] at hcs
  have hsqA : ∑ x, |Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))| ^ 2
      = 2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
    rw [Finset.sum_congr rfl fun x _ ↦ sq_abs _]
    exact sum_sqrt_sub_sq_eq p q
  have hsqB : ∑ x, |Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ))| ^ 2
      = 2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
    rw [Finset.sum_congr rfl fun x _ ↦ sq_abs _]
    exact sum_sqrt_add_sq_eq p q
  rw [hsqA, hsqB] at hcs
  have hBle : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ≤ 1 :=
    Qatlib.Concepts.MixedFidelity.FidelityMetric.bhattacharyya_le_one p q
  have hBge : 0 ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) :=
    Finset.sum_nonneg fun z _ ↦ Real.sqrt_nonneg _
  have hu : 0 ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2 := by
    have hs := mul_self_le_mul_self hBge hBle
    rw [← pow_two, one_mul] at hs
    linarith
  have heq : Real.sqrt (2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
      * Real.sqrt (2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
      = 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2) := by
    have hA : 0 ≤ 2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
      linarith
    calc
      Real.sqrt (2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
          * Real.sqrt (2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
          = Real.sqrt ((2 - 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
              * (2 + 2 * (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))) :=
            (Real.sqrt_mul hA _).symm
      _ = Real.sqrt (4 * (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2)) := by
            congr 1
            ring
      _ = Real.sqrt 4 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2) :=
            Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
  exact hcs.trans_eq heq

/-!
### The product law and subadditivity of total variation
-/

/-- The independent-coupling (product) law of two distributions: a distribution
on the pair type whose value at `(a, b)` is `r a * s b`.  This is the joint
outcome law of two independent streams, the distribution-level analogue of a
product state. -/
def prodDist {A B : Type*} [Fintype A] [Fintype B] (r : ProbDistribution A)
    (s : ProbDistribution B) : ProbDistribution (A × B) :=
  .mk' (fun z ↦ (r z.1 : ℝ) * (s z.2 : ℝ))
    (fun z ↦ mul_nonneg (Prob.zero_le_coe (p := r z.1)) (Prob.zero_le_coe (p := s z.2)))
    (by
      have h1 : ∑ z : A × B, (r z.1 : ℝ) * (s z.2 : ℝ)
          = ∑ a : A, ∑ b : B, (r a : ℝ) * (s b : ℝ) :=
        Fintype.sum_prod_type _
      rw [h1, ← Finset.sum_mul_sum, r.normalized, s.normalized, mul_one])

/-- The product law evaluated at a pair: `(prodDist r s) z = r z.1 * s z.2`
(definitional unfolding of the `mk'` construction). -/
@[simp]
theorem prodDist_apply {A B : Type*} [Fintype A] [Fintype B]
    (r : ProbDistribution A) (s : ProbDistribution B) (z : A × B) :
    (prodDist r s z : ℝ) = (r z.1 : ℝ) * (s z.2 : ℝ) :=
  rfl

/-- **Subadditivity of total variation under products.**  The TV distance of
two product laws is at most the sum of the marginal TV distances.  Proof: the
elementary pointwise split `|x u − y v| ≤ |x − y| · u + y · |u − v|` (a
two-term triangle on `(x − y) u + y (u − v)`), then the double sum factorizes
through `Fintype.sum_prod_type` / `Finset.sum_mul_sum` and normalization
absorbs the `∑ s` and `∑ r'` factors. -/
theorem tvDist_prodDist_le {A B : Type*} [Fintype A] [Fintype B]
    (r r' : ProbDistribution A) (s s' : ProbDistribution B) :
    tvDist (prodDist r s) (prodDist r' s') ≤ tvDist r r' + tvDist s s' := by
  have hpt : ∀ z : A × B,
      |(prodDist r s z : ℝ) - (prodDist r' s' z : ℝ)|
        ≤ |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
          + (r' z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)| := by
    intro z
    have e : (r z.1 : ℝ) * (s z.2 : ℝ) - (r' z.1 : ℝ) * (s' z.2 : ℝ)
        = ((r z.1 : ℝ) - (r' z.1 : ℝ)) * (s z.2 : ℝ)
          + (r' z.1 : ℝ) * ((s z.2 : ℝ) - (s' z.2 : ℝ)) := by ring
    have hs0 : 0 ≤ (s z.2 : ℝ) := Prob.zero_le_coe
    have hr0 : 0 ≤ (r' z.1 : ℝ) := Prob.zero_le_coe
    have h2 : |((r z.1 : ℝ) - (r' z.1 : ℝ)) * (s z.2 : ℝ)|
        + |(r' z.1 : ℝ) * ((s z.2 : ℝ) - (s' z.2 : ℝ))|
      = |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
        + (r' z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hr0]
    rw [prodDist_apply, prodDist_apply, e]
    exact (abs_add_le _ _).trans_eq h2
  have hsplit : tvDist (prodDist r s) (prodDist r' s')
      ≤ ∑ z : A × B, (|(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
        + (r' z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)|) :=
    Finset.sum_le_sum fun z _ ↦ hpt z
  have hex : (∑ z : A × B, (|(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
        + (r' z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)|))
      = (∑ a : A, |(r a : ℝ) - (r' a : ℝ)|) * (∑ b : B, (s b : ℝ))
        + (∑ a : A, (r' a : ℝ)) * (∑ b : B, |(s b : ℝ) - (s' b : ℝ)|) := by
    have h1 : (∑ z : A × B, (|(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
            + (r' z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)|))
        = ∑ a : A, ∑ b : B, (|(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ)
          + (r' a : ℝ) * |(s b : ℝ) - (s' b : ℝ)|) :=
      Fintype.sum_prod_type _
    have hin : ∀ a : A, (∑ b : B, (|(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ)
          + (r' a : ℝ) * |(s b : ℝ) - (s' b : ℝ)|))
        = (∑ b : B, |(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ))
          + (∑ b : B, (r' a : ℝ) * |(s b : ℝ) - (s' b : ℝ)|) :=
      fun a ↦ Finset.sum_add_distrib
    have h2 : (∑ a : A, ∑ b : B, (|(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ)
          + (r' a : ℝ) * |(s b : ℝ) - (s' b : ℝ)|))
        = (∑ a : A, ∑ b : B, |(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ))
          + (∑ a : A, ∑ b : B, (r' a : ℝ) * |(s b : ℝ) - (s' b : ℝ)|) := by
      rw [Finset.sum_congr rfl fun a _ ↦ hin a]
      exact Finset.sum_add_distrib
    rw [h1, h2, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  rw [hex] at hsplit
  rw [s.normalized, r'.normalized, mul_one, one_mul] at hsplit
  exact hsplit

/-!
### Exact collapse of the product-law TV distance along a shared factor
-/

/-- **Exact TV collapse along a shared left factor.**  When two product laws
share the same first factor, their TV distance is *exactly* the TV distance of
the two second factors: pointwise `|a·(r−s)| = a·|r−s|` (the shared weight is
nonnegative, so it factors out of the absolute value), the pair sum splits
(`Fintype.sum_prod_type`) and factorizes (`Finset.sum_mul_sum`), and
normalization absorbs the `∑ r` factor.  Round 4's subadditivity
`tvDist_prodDist_le` loses nothing on the shared factor — the triangle
inequality is an equality there.  Downstream, this turns the `≤`-chains that
cancel a common margin (round 4/6 `acceptProbN_gap_le`-style chains, the
round-9 coupled convexity chain) into exact equalities. -/
theorem tvDist_prodDist_left_eq {A B : Type*} [Fintype A] [Fintype B]
    (r : ProbDistribution A) (s s' : ProbDistribution B) :
    tvDist (prodDist r s) (prodDist r s') = tvDist s s' := by
  have hpt : ∀ z : A × B, |(prodDist r s z : ℝ) - (prodDist r s' z : ℝ)|
      = (r z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)| := by
    intro z
    rw [prodDist_apply, prodDist_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (Prob.zero_le_coe (p := r z.1))]
  have hsplit : ∑ z : A × B, (r z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)|
      = (∑ a : A, (r a : ℝ)) * ∑ b : B, |(s b : ℝ) - (s' b : ℝ)| := by
    have h1 : ∑ z : A × B, (r z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)|
        = ∑ a : A, ∑ b : B, (r a : ℝ) * |(s b : ℝ) - (s' b : ℝ)| :=
      Fintype.sum_prod_type _
    rw [h1, ← Finset.sum_mul_sum]
  calc tvDist (prodDist r s) (prodDist r s')
      = ∑ z : A × B, |(prodDist r s z : ℝ) - (prodDist r s' z : ℝ)| := rfl
    _ = ∑ z : A × B, (r z.1 : ℝ) * |(s z.2 : ℝ) - (s' z.2 : ℝ)| :=
        Finset.sum_congr rfl fun z _ ↦ hpt z
    _ = (∑ a : A, (r a : ℝ)) * ∑ b : B, |(s b : ℝ) - (s' b : ℝ)| := hsplit
    _ = tvDist s s' := by
        rw [r.normalized, one_mul]
        rfl

/-- **Exact TV collapse along a shared right factor** (mirror of
`tvDist_prodDist_left_eq`): product laws sharing their second factor are at
exactly the TV distance of the two first factors — pointwise
`|r a·s b − r' a·s b| = |r a − r' a|·s b`, the pair sum factorizes, and the
`∑ s` normalization absorbs the shared margin. -/
theorem tvDist_prodDist_right_eq {A B : Type*} [Fintype A] [Fintype B]
    (r r' : ProbDistribution A) (s : ProbDistribution B) :
    tvDist (prodDist r s) (prodDist r' s) = tvDist r r' := by
  have hpt : ∀ z : A × B, |(prodDist r s z : ℝ) - (prodDist r' s z : ℝ)|
      = |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ) := by
    intro z
    rw [prodDist_apply, prodDist_apply, ← sub_mul, abs_mul,
      abs_of_nonneg (Prob.zero_le_coe (p := s z.2))]
  have hsplit : ∑ z : A × B, |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
      = (∑ a : A, |(r a : ℝ) - (r' a : ℝ)|) * ∑ b : B, (s b : ℝ) := by
    have h1 : ∑ z : A × B, |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ)
        = ∑ a : A, ∑ b : B, |(r a : ℝ) - (r' a : ℝ)| * (s b : ℝ) :=
      Fintype.sum_prod_type _
    rw [h1, ← Finset.sum_mul_sum]
  calc tvDist (prodDist r s) (prodDist r' s)
      = ∑ z : A × B, |(prodDist r s z : ℝ) - (prodDist r' s z : ℝ)| := rfl
    _ = ∑ z : A × B, |(r z.1 : ℝ) - (r' z.1 : ℝ)| * (s z.2 : ℝ) :=
        Finset.sum_congr rfl fun z _ ↦ hpt z
    _ = (∑ a : A, |(r a : ℝ) - (r' a : ℝ)|) * ∑ b : B, (s b : ℝ) := hsplit
    _ = tvDist r r' := by
        rw [s.normalized, mul_one]
        rfl

/-!
### The tester gap bound
-/

omit [DecidableEq X] in
/-- The acceptance probability of an N-copy classical tester as a single sum
against the independent joint law on the pair-of-sequences type: summing over
outcome pairs `(x, y)` with `x ~ pⁿ`, `y ~ qⁿ` is summing against
`prodDist (seqDist p n) (seqDist q n)` on `(Fin n → X) × (Fin n → X)`. -/
theorem acceptProbN_eq_sum_prodDist (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p q n T
      = ∑ z : (Fin n → X) × (Fin n → X),
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)
            * (if T z.1 z.2 then (1 : ℝ) else 0) := by
  rw [acceptProbN, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun z _ ↦ by rw [prodDist_apply]

omit [DecidableEq X] in
/-- **Tester gap vs. total variation.**  The acceptance gap of *any* nonadaptive
N-copy classical tester between the `H₀` pair `(p, p)` and the pair `(p, q)` is
at most the TV distance of the corresponding independent joint laws: pointwise
`(μ − ν) · f ≤ |μ − ν|` for every outcome indicator `f ∈ {0, 1}` (if the law
difference is negative the product is negative, otherwise it is `|μ − ν|` times
an indicator), then sum. -/
theorem acceptProbN_gap_le_tvDist (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p p n T - acceptProbN p q n T
      ≤ tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
  have hsub : acceptProbN p p n T - acceptProbN p q n T
      = ∑ z : (Fin n → X) × (Fin n → X),
          ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ))
            * (if T z.1 z.2 then (1 : ℝ) else 0) := by
    rw [acceptProbN_eq_sum_prodDist p p n T, acceptProbN_eq_sum_prodDist p q n T,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦
      (sub_mul _ _ _).symm
  rw [hsub]
  have hle : (∑ z : (Fin n → X) × (Fin n → X),
        ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
          - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ))
          * (if T z.1 z.2 then (1 : ℝ) else 0))
      ≤ tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
    calc (∑ z : (Fin n → X) × (Fin n → X),
          ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ))
            * (if T z.1 z.2 then (1 : ℝ) else 0))
        ≤ ∑ z : (Fin n → X) × (Fin n → X),
            |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
              - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)| := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have h0 : 0 ≤ (if T z.1 z.2 then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have h1 : (if T z.1 z.2 then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          calc ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
                - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ))
                * (if T z.1 z.2 then (1 : ℝ) else 0)
              ≤ |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
                  - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)|
                  * (if T z.1 z.2 then (1 : ℝ) else 0) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) h0
            _ ≤ |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
                  - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)| * 1 :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
                  - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)| := mul_one _
      _ = tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
            (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := rfl
  exact hle

/-- **The N-copy sequence-type Fuchs–van de Graaf bound.**  The TV distance of
the sequence laws `pⁿ, qⁿ` is at most `2 √(1 − B(p,q)^{2n})`: the one-copy
bound of `tvDist_le_two_sqrt_one_sub_sq` instantiated at the sequence type,
with the Bhattacharyya product law `bhattacharyya_seqDist_eq_pow` collapsing
`B(pⁿ, qⁿ)²` to `B(p, q)^{2n}`. -/
theorem tvDist_seqDist_le (p q : ProbDistribution X) (n : ℕ) :
    tvDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)
      ≤ 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  have h := tvDist_le_two_sqrt_one_sub_sq (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)
  have hS : (∑ x : Fin n → X,
        Real.sqrt ((Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n x : ℝ) * (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n x : ℝ)))
      = (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ n := by
    rw [← Qatlib.Concepts.MixedFidelity.FidelityMetric.bhattacharyya_seqDist_eq_pow]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply]
    rw [← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun i _ ↦ mul_nonneg
        (Prob.zero_le_coe (p := p (x i))) (Prob.zero_le_coe (p := q (x i)))]
  rw [hS] at h
  rw [show ((∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ n) ^ 2
      = (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) from by
      rw [pow_two, ← pow_add, Nat.two_mul]] at h
  exact h

/-- **N-copy classical tester gap bound.**  For *every* nonadaptive N-copy
classical tester, the acceptance gap between `H₀` (both streams `p`) and the
pair `(p, q)` is at most `2 √(1 − B(p,q)^{2n})`.  The chain: the per-outcome
acceptance difference is bounded by the TV distance of the independent joint
laws (`acceptProbN_gap_le_tvDist`), product subadditivity collapses
`tvDist (pⁿ ⊗ pⁿ) (pⁿ ⊗ qⁿ)` to `tvDist pⁿ qⁿ` (the `pⁿ`-margin cancels by
`tvDist_self`), and the sequence-type Fuchs–van de Graaf bound closes.  No
tester can distinguish better than the geometric fidelity decay of
`fidelity_ofClassical_seqDist`. -/
theorem acceptProbN_gap_le (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p p n T - acceptProbN p q n T
      ≤ 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  refine (acceptProbN_gap_le_tvDist p q n T).trans ?_
  refine le_trans
    (tvDist_prodDist_le (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) ?_
  rw [tvDist_self, zero_add]
  exact tvDist_seqDist_le p q n

/-!
### The copy-complexity seed
-/

/-- **Copy-complexity seed (algebraic form).**  Suppose a classical N-copy
tester accepts the `H₀` pair `(p, p)` with probability at least `c`, and
accepts the `H₁` pair `(p, q)` — whose Bhattacharyya coefficient is at most
`1 − ε` — with probability at most `1 − c`.  Then, for `c ≥ 1/2`,
`(2c − 1)² ≤ 4 (1 − B(p,q)^{2n})`.  This is the algebraic form of the
qualitative seed "acceptance close to 1 forces n ≳ log(1/ε) / log(1/B(p,q))":
c close to `1` makes the left side close to `4`, while `B ≤ 1 − ε` forces the
right side's slack `1 − B^{2n}` (at least `ε`) to decay geometrically in `n`.
The logarithmic version belongs to the research draft; Lean records only the
algebra. -/
theorem testerGap_copyComplexity_seed (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) {ε c : ℝ} (hε : 0 < ε)
    (hB : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ≤ 1 - ε)
    (hc : 1 / 2 ≤ c) (h0 : c ≤ acceptProbN p p n T)
    (h1 : acceptProbN p q n T ≤ 1 - c) :
    (2 * c - 1) ^ 2
      ≤ 4 * (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
  have hBge : 0 ≤ (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) :=
    Finset.sum_nonneg fun z _ ↦ Real.sqrt_nonneg _
  have hBle : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ≤ 1 := by linarith
  have hpow : (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) ≤ 1 :=
    pow_le_one₀ hBge hBle
  have hxp : 0 ≤ 1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n) := by
    linarith
  have hgap : 2 * c - 1 ≤ acceptProbN p p n T - acceptProbN p q n T := by linarith
  have hnn : 0 ≤ 2 * c - 1 := by linarith
  have hchain : 2 * c - 1
      ≤ 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) :=
    hgap.trans (acceptProbN_gap_le p q n T)
  have h4 : (2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))
      ^ (2 * n))) ^ 2
      = 4 * (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ (2 * n)) := by
    rw [mul_pow, Real.sq_sqrt hxp]
    norm_num
  rw [pow_two, ← h4, pow_two]
  exact mul_self_le_mul_self hnn hchain


/-!
### The positive-part decomposition of total variation (round 5)
-/

omit [DecidableEq X] in
/-- Normalization as a zero total: the sum of the pointwise differences of two
distributions vanishes — the identity that makes the positive and negative
parts of `p − q` carry equal totals. -/
theorem sum_coe_sub_eq_zero (p q : ProbDistribution X) :
    (∑ x, ((p x : ℝ) - (q x : ℝ))) = 0 := by
  rw [Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self]

omit [DecidableEq X] in
/-- The positive part of the distribution difference: the total excess of `p`
over `q` on the set where `q x < p x`.  Together with normalization this
controls the whole TV distance: `tvDist p q = 2 * posSum p q`
(`tvDist_eq_two_mul_posSum`). -/
def posSum (p q : ProbDistribution X) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => (q x : ℝ) < (p x : ℝ)), ((p x : ℝ) - (q x : ℝ))

omit [DecidableEq X] in
/-- Filter form vs indicator form of the positive part (`Finset.sum_filter`
as the bridge). -/
theorem posSum_eq_sum_ite (p q : ProbDistribution X) :
    posSum p q
      = ∑ x, (if (q x : ℝ) < (p x : ℝ) then ((p x : ℝ) - (q x : ℝ)) else 0) :=
  Finset.sum_filter _ _

omit [DecidableEq X] in
/-- **TV split identity.**  The undivided total-variation distance is twice
the positive part of the difference: pointwise `|t| = 2·max(t, 0) − t` (case
split on the sign, in indicator form), and normalization
(`sum_coe_sub_eq_zero`) cancels the `−t` total.  This is the exact classical
identity behind "the two error probabilities of a threshold test sum to the
statistical distance". -/
theorem tvDist_eq_two_mul_posSum (p q : ProbDistribution X) :
    tvDist p q = 2 * posSum p q := by
  have hpt : ∀ x : X, |(p x : ℝ) - (q x : ℝ)|
      = 2 * (if (q x : ℝ) < (p x : ℝ) then ((p x : ℝ) - (q x : ℝ)) else 0)
        - ((p x : ℝ) - (q x : ℝ)) := by
    intro x
    by_cases h : (q x : ℝ) < (p x : ℝ)
    · rw [if_pos h, abs_of_pos (by linarith : (0 : ℝ) < (p x : ℝ) - (q x : ℝ))]; ring
    · rw [if_neg h, abs_of_nonpos (by linarith : (p x : ℝ) - (q x : ℝ) ≤ 0)]; ring
  have hs : (∑ x : X, |(p x : ℝ) - (q x : ℝ)|)
      = 2 * (∑ x : X, (if (q x : ℝ) < (p x : ℝ)
            then ((p x : ℝ) - (q x : ℝ)) else 0)) := by
    have h1 : (∑ x : X, |(p x : ℝ) - (q x : ℝ)|)
        = ∑ x : X, (2 * (if (q x : ℝ) < (p x : ℝ)
              then ((p x : ℝ) - (q x : ℝ)) else 0)
            - ((p x : ℝ) - (q x : ℝ))) :=
      Finset.sum_congr rfl fun x _ ↦ hpt x
    rw [h1, Finset.sum_sub_distrib, Finset.mul_sum, sum_coe_sub_eq_zero, sub_zero]
  show (∑ x : X, |(p x : ℝ) - (q x : ℝ)|) = 2 * posSum p q
  rw [hs, ← posSum_eq_sum_ite]

/-!
### The classical Fuchs–van de Graaf lower bound (round 5)
-/

omit [DecidableEq X] in
/-- The lower-bound variance identity: `1 − B` is exactly the total of
`√p · (√p − √q)` — normalization plus the entrywise `√p · √p = p` and
`√p · √q = √(p q)`. -/
theorem one_sub_bhattacharyya_eq (p q : ProbDistribution X) :
    (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
      = ∑ x, Real.sqrt ((p x : ℝ)) * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) := by
  have hpt : ∀ x : X,
      Real.sqrt ((p x : ℝ)) * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)))
      = (p x : ℝ) - Real.sqrt ((p x : ℝ) * (q x : ℝ)) := by
    intro x
    have hp : Real.sqrt ((p x : ℝ)) * Real.sqrt ((p x : ℝ)) = (p x : ℝ) :=
      Real.mul_self_sqrt Prob.zero_le_coe
    have hmul : Real.sqrt ((p x : ℝ)) * Real.sqrt ((q x : ℝ))
        = Real.sqrt ((p x : ℝ) * (q x : ℝ)) :=
      (Real.sqrt_mul Prob.zero_le_coe _).symm
    linear_combination hp - hmul
  calc (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))))
      = (∑ x, (p x : ℝ)) - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) := by
        rw [p.normalized]
    _ = ∑ x, ((p x : ℝ) - Real.sqrt ((p x : ℝ) * (q x : ℝ))) :=
        (Finset.sum_sub_distrib _ _).symm
    _ = ∑ x, Real.sqrt ((p x : ℝ)) * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) :=
        Finset.sum_congr rfl fun x _ ↦ (hpt x).symm

omit [DecidableEq X] in
/-- **Classical Fuchs–van de Graaf inequality (lower deviation form).**  The
undivided total-variation distance of two distributions is at least `2 (1 − B)`,
where `B` is their Bhattacharyya coefficient.  Route: `1 − B` is the total of
`√p (√p − √q)` (`one_sub_bhattacharyya_eq`); on the positive set `{q < p}` each
term is at most `(√p + √q)(√p − √q) = p − q` (the monotone factor
`√p ≤ √p + √q` times the nonnegative gap, then the difference-of-squares
identity), on the complement it is nonpositive — so `1 − B ≤ posSum`, and the
TV split identity doubles it. -/
theorem two_mul_one_sub_bhattacharyya_le_tvDist (p q : ProbDistribution X) :
    2 * (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))) ≤ tvDist p q := by
  have hcore : (∑ x, Real.sqrt ((p x : ℝ))
        * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)))) ≤ posSum p q := by
    rw [posSum_eq_sum_ite]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h : (q x : ℝ) < (p x : ℝ)
    · rw [if_pos h]
      have hpq : Real.sqrt ((q x : ℝ)) < Real.sqrt ((p x : ℝ)) :=
        Real.sqrt_lt_sqrt Prob.zero_le_coe h
      have hnn : 0 ≤ Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)) := by linarith
      have hfac : Real.sqrt ((p x : ℝ))
          * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)))
          ≤ (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ)))
            * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ))) :=
        have hsq : 0 ≤ Real.sqrt ((q x : ℝ)) := Real.sqrt_nonneg _
        mul_le_mul_of_nonneg_right
          (show Real.sqrt ((p x : ℝ))
              ≤ Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ)) by linarith) hnn
      have hexp : (Real.sqrt ((p x : ℝ)) + Real.sqrt ((q x : ℝ)))
          * (Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)))
          = (p x : ℝ) - (q x : ℝ) := by
        have hp : Real.sqrt ((p x : ℝ)) * Real.sqrt ((p x : ℝ)) = (p x : ℝ) :=
          Real.mul_self_sqrt Prob.zero_le_coe
        have hq : Real.sqrt ((q x : ℝ)) * Real.sqrt ((q x : ℝ)) = (q x : ℝ) :=
          Real.mul_self_sqrt Prob.zero_le_coe
        linear_combination hp - hq
      exact hfac.trans_eq hexp
    · rw [if_neg h]
      have hpq : Real.sqrt ((p x : ℝ)) ≤ Real.sqrt ((q x : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hnn : Real.sqrt ((p x : ℝ)) - Real.sqrt ((q x : ℝ)) ≤ 0 := by linarith
      have hsp : 0 ≤ Real.sqrt ((p x : ℝ)) := Real.sqrt_nonneg _
      exact mul_nonpos_of_nonneg_of_nonpos hsp hnn
  rw [one_sub_bhattacharyya_eq, tvDist_eq_two_mul_posSum]
  exact mul_le_mul_of_nonneg_left hcore (by norm_num)

/-- **The two-sided classical Fuchs–van de Graaf sandwich.**  Both deviation
forms hold with the undivided convention:
`2 (1 − B) ≤ tvDist ≤ 2 √(1 − B²)` — the classical analogue of the quantum
Fuchs–van de Graaf pair, entirely within the distribution layer (round 4's
upper bound composed with round 5's lower bound). -/
theorem classical_fvdG_two_sided (p q : ProbDistribution X) :
    2 * (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ)))) ≤ tvDist p q
      ∧ tvDist p q
        ≤ 2 * Real.sqrt (1 - (∑ z, Real.sqrt ((p z : ℝ) * (q z : ℝ))) ^ 2) :=
  ⟨two_mul_one_sub_bhattacharyya_le_tvDist p q,
    tvDist_le_two_sqrt_one_sub_sq p q⟩

/-!
### Threshold tests attain the gap (tightness, round 5)
-/

omit [DecidableEq X] in
/-- The expectation gap of a Boolean test `S` between two distributions:
`E_p[S] − E_q[S]` as a single sum of indicator-weighted differences of the
laws. -/
def boolGap (p q : ProbDistribution X) (S : X → Bool) : ℝ :=
  ∑ x, ((p x : ℝ) - (q x : ℝ)) * (if S x then (1 : ℝ) else 0)

omit [DecidableEq X] in
/-- **No Boolean test beats the positive part.**  For every Boolean test the
expectation gap is at most `posSum p q`: on the positive set `{q < p}` the
indicator-weighted nonnegative difference is at most the difference itself; on
the complement the weighted nonpositive difference is at most zero. -/
theorem boolGap_le_posSum (p q : ProbDistribution X) (S : X → Bool) :
    boolGap p q S ≤ posSum p q := by
  show (∑ x, ((p x : ℝ) - (q x : ℝ)) * (if S x then (1 : ℝ) else 0)) ≤ posSum p q
  rw [posSum_eq_sum_ite]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h : (q x : ℝ) < (p x : ℝ)
  · have h1 : (if S x then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : 0 ≤ (p x : ℝ) - (q x : ℝ) := by linarith
    calc ((p x : ℝ) - (q x : ℝ)) * (if S x then (1 : ℝ) else 0)
        ≤ ((p x : ℝ) - (q x : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = (if (q x : ℝ) < (p x : ℝ) then ((p x : ℝ) - (q x : ℝ)) else 0) := by
          rw [mul_one, if_pos h]
  · have h1 : 0 ≤ (if S x then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h2 : (p x : ℝ) - (q x : ℝ) ≤ 0 := by linarith
    calc ((p x : ℝ) - (q x : ℝ)) * (if S x then (1 : ℝ) else 0)
        ≤ 0 * (if S x then (1 : ℝ) else 0) := mul_le_mul_of_nonneg_right h2 h1
      _ = (if (q x : ℝ) < (p x : ℝ) then ((p x : ℝ) - (q x : ℝ)) else 0) := by
          rw [zero_mul, if_neg h]

omit [DecidableEq X] in
/-- **The threshold test attains the positive part.**  The Boolean test
`x ↦ decide (q x < p x)` — accept exactly on the positive-difference set — has
expectation gap exactly `posSum p q`: every indicator-weighted difference
collapses to its positive part. -/
theorem boolGap_threshold_eq_posSum (p q : ProbDistribution X) :
    boolGap p q (fun x => decide ((q x : ℝ) < (p x : ℝ))) = posSum p q := by
  show (∑ x, ((p x : ℝ) - (q x : ℝ))
      * (if decide ((q x : ℝ) < (p x : ℝ)) then (1 : ℝ) else 0)) = posSum p q
  rw [posSum_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (q x : ℝ) < (p x : ℝ)
  · rw [if_pos h, if_pos (decide_eq_true h), mul_one]
  · rw [if_neg h, if_neg (by simp [h]), mul_zero]

/-!
### The paired N-copy threshold tester (round 5)
-/

omit [DecidableEq X] in
/-- **The paired tester gap as a Boolean expectation gap.**  The acceptance
gap of any nonadaptive N-copy tester between the `H₀` pair `(p, p)` and the
pair `(p, q)` is exactly the `boolGap` of the independent joint laws on the
pair-of-sequences type, for the Boolean test reading the decision rule off the
two observed sequences. -/
theorem acceptProbN_gap_eq_boolGap (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p p n T - acceptProbN p q n T
      = boolGap (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n)) (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n))
          (fun z : (Fin n → X) × (Fin n → X) => T z.1 z.2) := by
  rw [acceptProbN_eq_sum_prodDist p p n T, acceptProbN_eq_sum_prodDist p q n T,
    ← Finset.sum_sub_distrib]
  rw [show boolGap (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n)) (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n))
        (fun z : (Fin n → X) × (Fin n → X) => T z.1 z.2)
      = ∑ z : (Fin n → X) × (Fin n → X),
          ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ))
            * (if T z.1 z.2 then (1 : ℝ) else 0) from rfl]
  exact Finset.sum_congr rfl fun z _ ↦ (sub_mul _ _ _).symm

omit [DecidableEq X] in
/-- **The paired N-copy bound is tight at half the TV distance.**  Every
nonadaptive N-copy tester's acceptance gap is at most *half* the TV distance of
the independent joint laws — improving round 4's `acceptProbN_gap_le_tvDist`
by the factor 2, because the gap is a Boolean expectation gap
(`acceptProbN_gap_eq_boolGap`) and no Boolean test beats the positive part
(`boolGap_le_posSum`). -/
theorem acceptProbN_gap_le_half_tvDist (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbN p p n T - acceptProbN p q n T
      ≤ (1 / 2) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
  rw [acceptProbN_gap_eq_boolGap p q n T, tvDist_eq_two_mul_posSum]
  have hinv : (1 / 2 : ℝ) * (2 * posSum (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
      (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)))
      = posSum (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
        (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
    ring
  rw [hinv]
  exact boolGap_le_posSum _ _ _

omit [DecidableEq X] in
/-- **A threshold N-copy tester attains half the TV distance.**  There is a
tester — accepting exactly on the positive-difference set of the joint laws,
`T x y = decide (ν (x, y) < μ (x, y))` with `μ = pⁿ ⊗ pⁿ`, `ν = pⁿ ⊗ qⁿ` —
whose acceptance gap equals *half* the TV distance of the joint laws: the
general tightness statement `boolGap_threshold_eq_posSum` instantiated at the
pair-of-sequences type. -/
theorem exists_NCopyClassicalTester_eq_half_tvDist (p q : ProbDistribution X) (n : ℕ) :
    ∃ T : NCopyClassicalTester X n,
      acceptProbN p p n T - acceptProbN p q n T
        = (1 / 2) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n))
            (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) := by
  refine ⟨fun x y => decide
      ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) (x, y) : ℝ)
        < (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (x, y) : ℝ)), ?_⟩
  rw [acceptProbN_gap_eq_boolGap p q n
      (fun x y => decide ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) (x, y) : ℝ)
        < (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (x, y) : ℝ)))]
  have hbridge :
      (fun z : (Fin n → X) × (Fin n → X) =>
        (fun (x : Fin n → X) (y : Fin n → X) =>
          decide ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) (x, y) : ℝ)
            < (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (x, y) : ℝ))) z.1 z.2)
        = (fun z : (Fin n → X) × (Fin n → X) =>
          decide ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n) z : ℝ)
            < (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) z : ℝ))) := by
    funext z
    rfl
  rw [hbridge, boolGap_threshold_eq_posSum, tvDist_eq_two_mul_posSum]
  ring

end ClassicalGap

end Qatlib.FidelityTestingAdaptivity
