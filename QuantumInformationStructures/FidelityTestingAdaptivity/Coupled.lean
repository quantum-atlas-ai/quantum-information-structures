import QuantumInformationStructures.FidelityTestingAdaptivity.ClassicalGap
import QuantumInformationStructures.FidelityTestingAdaptivity.Adaptive
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ClassicalCopies


/-!
# Common-latent coupling model for two-stream fidelity testing

This module opens the **R2 common-latent coupling layer** (research draft §5.8,
residual 10): the quantitative docking point where the two streams *share a
latent variable*, which is exactly the structure of the null hypothesis `H₀` (both
streams are copies of one shared unknown state) and of the mixed-likelihood
hard-family route.  It is the first block of that layer — the model, the
surviving bounds, and the separation example that shows what the independent
N-copy analysis of `NCopy.lean`/`ClassicalGap.lean` cannot see.

**Main line a — the coupling model.**  A latent law `Z : ProbDistribution W`
and two conditional laws `r s : W → ProbDistribution X` define, at horizon `n`,
the *coupled law*

`coupledLaw Z r s n : ProbDistribution ((Fin n → X) × (Fin n → X))`,
`coupledLaw Z r s n (x, y) = ∑ w, Z w · (∏ i, r w (x i)) · (∏ i, s w (y i))`:

given the latent value `w`, the two outcome sequences are conditionally
independent, the first stream running `n` draws of `r w` and the second `n`
draws of `s w`.  The `H₀` coupling is `coupledLaw Z r r n` (same conditional on
both streams); the `H₁` candidate keeps the latent shared but flips the second
conditional (`coupledLaw Z r s n`, `r ≠ s` somewhere).  Verified:

* `coupledLaw_sum_eq_one` — normalization: the pair-sum factorizes per latent
  value (`sum_pair_comm_aux` + `Finset.mul_sum`), each factor closing by the
  round-3 `seqDist_sum_eq_one`.
* `coupledLaw_marginal_fst` / `coupledLaw_marginal_snd` — the marginal
  characterization: the first (second) stream's sequence law is the *mixture*
  `mixtureSeqDist Z r n = ∑ w, Z w · (r w)ⁿ`.  A mixture of product laws is not
  a product law: this is the substance of R2 — the streams are **not
  independent** (unless the latent is degenerate), witnessed concretely by
  `mixtureSeqDist_coinHalf_ne_seqDist` (fair latent + point-mass conditionals:
  `P(x = (T,T)) = 1/2` under the mixture vs `1/4` under i.i.d.).
* `coupledLaw_constant_apply` — the degenerate bridge: a point-mass latent
  collapses the coupled law to the independent product law
  `prodDist (r w₀)ⁿ (s w₀)ⁿ` of `NCopy.lean`.  The independent-stream model is
  exactly the zero-coupling fiber of this one.

**Main line b — which bounds survive.**  The round-5 `boolGap`/`tvDist`
machinery is law-agnostic (it never used independence — only that acceptance
is a Boolean test against the joint law):

* `boolGap_le_half_tvDist` — the master law-agnostic bound: *every* Boolean
  test's expectation gap between *any* two laws is at most half their TV
  distance (`boolGap_le_posSum` + `tvDist_eq_two_mul_posSum`).
* `acceptProbC` — the acceptance probability of an N-copy decision rule under
  an *arbitrary* joint law on the pair-of-sequences type;
  `acceptProbC_eq_acceptProbN` shows it extends the round-3 `acceptProbN`
  (independent laws are a special case, one-line through
  `acceptProbN_eq_sum_prodDist`), and `acceptProbC_gap_le_half_tvDist`
  instantiates the master bound: any tester's gap between the coupled `H₀`
  `coupledLaw Z r r n` and the coupled `H₁` `coupledLaw Z r s n` is at most
  `½ · tvDist` of the two coupled laws.
* `tvDist_coupledLaw_le_sum` — the **TV convexity step**: the TV distance of
  two mixtures is at most the mixture of the TV distances
  (`Finset.abs_sum_le_sum_abs` + weight nonnegativity, then `Finset.sum_comm`).
  Each per-latent term is *exactly* the round-4/5 paired independent problem.
* `tvDist_coupledLaw_le` — the **first controlled regime**: same latent,
  different conditionals — `tvDist (coupledLaw Z r r n) (coupledLaw Z r s n)
  ≤ ∑ w, Z w · 2·√(1 − B(r w, s w)^{2n})`, by convexity + per-`w` product
  subadditivity (`tvDist_prodDist_le`, the shared margin cancels) + the
  sequence-type Fuchs–van de Graaf bound (`tvDist_seqDist_le`).
* `acceptProbC_coupled_gap_le` — the composed coupled bound: every tester's
  coupled gap is at most `∑ w, Z w · √(1 − B(r w, s w)^{2n})` — the *mixture of
  geometric barriers*.  Independent-stream hardness at every latent value
  (`B(r w, s w) ≤ 1 − δ`) survives verbatim into the coupling.
* The **separation regime** (same marginals, different coupling) is where the
  independent-stream toolbox has nothing to say — see the separation example
  below.

**The separation example (coupling carries information).**  Binary latent,
binary outcomes, fair coin `Z = coinHalf`, point-mass conditionals
`ptFlip w = δ_w`.  At `n = 1`, the coupled law is the perfectly correlated
coin (`coupledLaw coinHalf ptFlip ptFlip 1 (x, y) = ½·[x 0 = y 0]`,
`coupledLaw_coinHalf_one_apply`) while the independent law with the *same
marginals* is the product fair coin.  Verified:

* `fairCoupling_same_marginals` — both joint laws have identical first and
  second marginals (the fair coin): marginal TV = 0.
* `tvDist_coinHalf_coupled_eq_one` — their joint TV distance is *exactly 1*
  (maximal for the undivided convention up to the trivial bound 2): a tester
  observing both streams jointly separates the coupling with certainty
  (Bhattacharyya `1/√2`, numerically; research draft §5.8), while no
  single-stream statistic can.  The coupling itself carries information — the
  direction of the R2 hard family.

Everything stays in the distribution layer: no `MState`, no channel, no
tensor power (residual 9 unchanged), and the quantum FvdG / DPI gap
(residual 3) is untouched.

**Round 10 — the coupling layer's adaptivity transfer and the A_ρ hard
family.**  Three additions (research draft §5.8 round 10):

* `tvDist_coupledLaw_le_mixture` — the convexity chain with the shared margin
  collapsed *exactly* through the new `tvDist_prodDist_left_eq` (the eefa60aa
  legacy lemma, now in `ClassicalGap.lean`): coupled TV ≤ the latent mixture
  of per-value sequence TV distances, no triangle loss on the shared factor.
* `acceptProbAC` / `acceptProbRandAC` — the round-6/7 adaptive and seeded
  adaptive classes at an *arbitrary* joint law: the induced-accept extraction
  never referenced the law, so every law-agnostic bound transfers verbatim
  (`acceptProbAC_gap_le_half_tvDist`, `acceptProbAC_coupled_gap_le`,
  `acceptProbRandAC_gap_le_half_tvDist`, `acceptProbRandAC_coupled_gap_le`).
  Adaptivity and randomization do not help at the coupled laws either —
  fixed horizon, accept-event level, the same honest scope as rounds 6–7.
* `arhoDist` — the **A_ρ same-marginal family** pinned into Lean: fair-coin
  marginals at every `ρ` (`arhoDist_same_marginals`), endpoints exactly the
  R9 separation pair (`arhoDist_one_apply` / `arhoDist_zero_apply`), the
  *exact* laws `TV(A_ρ, coupled) = 1 − ρ`
  (`tvDist_arhoDist_coupled_eq_one_sub_rho`) and `B(A_ρ, coupled) =
  √((1+ρ)/2)` (`bhattacharyya_arhoDist_coupled_eq`) — the quarter-speed
  B/TV separation of research draft §5.8 item 6, now formal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.FidelityTestingAdaptivity

open scoped BigOperators

section Coupled

variable {W X : Type*} [Fintype W] [Fintype X]

/-!
### The common-latent coupling law
-/

/-- Proof helper: move a latent weight out of a pair-type sum with a curried
summand — `∑ z : A × B, ∑ c, F c z.1 z.2 = ∑ c, ∑ a, ∑ b, F c a b`.  The swap
is `Finset.sum_comm` (a Miller pattern in the two bound variables), the pair
split is `Fintype.sum_prod_type'` applied with an *explicit* curried function
(rewriting with it fails: its pattern `?f z.1 z.2` has projections, not
variables, in argument position). -/
theorem sum_pair_comm_aux {A B : Type*} [Fintype A] [Fintype B] {C : Type*} [Fintype C]
    (F : C → A → B → ℝ) :
    ∑ z : A × B, ∑ c, F c z.1 z.2 = ∑ c, ∑ a, ∑ b, F c a b := by
  calc ∑ z : A × B, ∑ c, F c z.1 z.2
      = ∑ c, ∑ z : A × B, F c z.1 z.2 := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F c a b := by
        exact Finset.sum_congr rfl fun c _ ↦
          Fintype.sum_prod_type' (f := fun a b ↦ F c a b)

/-- **The common-latent coupling law.**  Given a latent law `Z` on `W` and
conditional laws `r s : W → ProbDistribution X`, the law on
`(Fin n → X) × (Fin n → X)` under which the latent value `w ~ Z` is drawn once
and shared, and — conditionally on `w` — the two outcome sequences are
independent, the first stream being `n` draws of `r w` and the second `n` draws
of `s w`.  `coupledLaw Z r r n` is the `H₀` coupling (both streams run the same
conditional on the shared latent); `coupledLaw Z r s n` is the `H₁` candidate
(shared latent, different conditional on the second stream). -/
def coupledLaw (Z : ProbDistribution W) (r s : W → ProbDistribution X) (n : ℕ) :
    ProbDistribution ((Fin n → X) × (Fin n → X)) :=
  .mk' (fun z ↦ ∑ w, (Z w : ℝ) * (∏ i, (r w (z.1 i) : ℝ)) * (∏ i, (s w (z.2 i) : ℝ)))
    (fun z ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (mul_nonneg (Prob.zero_le_coe (p := Z w))
        (Finset.prod_nonneg fun i _ ↦ Prob.zero_le_coe (p := r w (z.1 i))))
        (Finset.prod_nonneg fun i _ ↦ Prob.zero_le_coe (p := s w (z.2 i))))
    (by
      show ∑ z : (Fin n → X) × (Fin n → X),
          ∑ w, (Z w : ℝ) * (∏ i, (r w (z.1 i) : ℝ)) * (∏ i, (s w (z.2 i) : ℝ)) = 1
      rw [sum_pair_comm_aux (fun w (a b : Fin n → X) ↦
        (Z w : ℝ) * (∏ i, (r w (a i) : ℝ)) * (∏ i, (s w (b i) : ℝ)))]
      have hinner : ∀ (w : W) (a : Fin n → X),
          ∑ b : Fin n → X, (Z w : ℝ) * (∏ i, (r w (a i) : ℝ)) * (∏ i, (s w (b i) : ℝ))
            = (Z w : ℝ) * ∏ i, (r w (a i) : ℝ) := by
        intro w a
        rw [← Finset.mul_sum, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_sum_eq_one, mul_one]
      have hTw : ∀ w : W, ∑ a : Fin n → X, ∑ b : Fin n → X,
          (Z w : ℝ) * (∏ i, (r w (a i) : ℝ)) * (∏ i, (s w (b i) : ℝ)) = (Z w : ℝ) := by
        intro w
        rw [Finset.sum_congr rfl fun a _ ↦ hinner w a, ← Finset.mul_sum,
          Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_sum_eq_one, mul_one]
      rw [Finset.sum_congr rfl fun w _ ↦ hTw w, Z.normalized])

/-- The coupled law evaluated at a pair of sequences is the latent mixture of
per-latent conditionally independent products (definitional unfolding of the
`mk'` construction). -/
@[simp]
theorem coupledLaw_apply (Z : ProbDistribution W) (r s : W → ProbDistribution X)
    (n : ℕ) (z : (Fin n → X) × (Fin n → X)) :
    (coupledLaw Z r s n z : ℝ)
      = ∑ w, (Z w : ℝ) * (∏ i, (r w (z.1 i) : ℝ)) * (∏ i, (s w (z.2 i) : ℝ)) :=
  rfl

/-- **Normalization of the coupling law.**  Summing the coupled law over all
sequence pairs gives `1`: the pair-sum factorizes per latent value into the
two sequence normalizations (`seqDist_sum_eq_one`), each latent weight
absorbing a `1`, and the latent law itself normalizes. -/
theorem coupledLaw_sum_eq_one (Z : ProbDistribution W) (r s : W → ProbDistribution X)
    (n : ℕ) :
    ∑ z : (Fin n → X) × (Fin n → X), (coupledLaw Z r s n z : ℝ) = 1 :=
  (coupledLaw Z r s n).normalized

/-!
### The mixture marginal
-/

/-- **The mixture-of-products marginal.**  The sequence law of a single stream
under the coupling: `∑ w, Z w · (r w)ⁿ` — the latent mixture of the per-value
product laws.  Unless the latent is degenerate this is *not* a product law
(the stream draws are exchangeable but dependent), which is the substance of
the R2 model: `mixtureSeqDist Z r n ≠ seqDist (∑ w, Z w · r w) n` in general
(`mixtureSeqDist_coinHalf_ne_seqDist`). -/
def mixtureSeqDist (Z : ProbDistribution W) (r : W → ProbDistribution X) (n : ℕ) :
    ProbDistribution (Fin n → X) :=
  .mk' (fun x ↦ ∑ w, (Z w : ℝ) * ∏ i, (r w (x i) : ℝ))
    (fun x ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Prob.zero_le_coe (p := Z w))
        (Finset.prod_nonneg fun i _ ↦ Prob.zero_le_coe (p := r w (x i))))
    (by
      show ∑ x : Fin n → X, ∑ w, (Z w : ℝ) * ∏ i, (r w (x i) : ℝ) = 1
      rw [Finset.sum_comm]
      have hTw : ∀ w : W,
          ∑ x : Fin n → X, (Z w : ℝ) * ∏ i, (r w (x i) : ℝ) = (Z w : ℝ) := by
        intro w
        rw [← Finset.mul_sum, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_sum_eq_one, mul_one]
      rw [Finset.sum_congr rfl fun w _ ↦ hTw w, Z.normalized])

/-- The mixture marginal evaluated at a sequence is the latent mixture of the
per-value products (definitional unfolding). -/
@[simp]
theorem mixtureSeqDist_apply (Z : ProbDistribution W) (r : W → ProbDistribution X)
    (n : ℕ) (x : Fin n → X) :
    (mixtureSeqDist Z r n x : ℝ) = ∑ w, (Z w : ℝ) * ∏ i, (r w (x i) : ℝ) :=
  rfl

/-- **Normalization of the mixture marginal** (standalone companion of
`seqDist_sum_eq_one`): a convex mixture of normalized laws is normalized. -/
theorem mixtureSeqDist_sum_eq_one (Z : ProbDistribution W) (r : W → ProbDistribution X)
    (n : ℕ) :
    ∑ x : Fin n → X, (mixtureSeqDist Z r n x : ℝ) = 1 :=
  (mixtureSeqDist Z r n).normalized

/-- **Marginal characterization, first stream.**  Summing the coupled law over
the second stream's sequences returns the mixture marginal: the first stream's
law is `∑ w, Z w · (r w)ⁿ`, *not* an independent product.  The second summand
of the coupling (here `s`) is invisible to the first stream. -/
theorem coupledLaw_marginal_fst (Z : ProbDistribution W) (r s : W → ProbDistribution X)
    (n : ℕ) (x : Fin n → X) :
    ∑ y : Fin n → X, (coupledLaw Z r s n (x, y) : ℝ)
      = (mixtureSeqDist Z r n x : ℝ) := by
  simp only [coupledLaw_apply, mixtureSeqDist_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.mul_sum, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_sum_eq_one, mul_one]

/-- **Marginal characterization, second stream.**  Symmetric: summing over the
first stream's sequences returns the second conditional's mixture marginal
`∑ w, Z w · (s w)ⁿ`. -/
theorem coupledLaw_marginal_snd (Z : ProbDistribution W) (r s : W → ProbDistribution X)
    (n : ℕ) (y : Fin n → X) :
    ∑ x : Fin n → X, (coupledLaw Z r s n (x, y) : ℝ)
      = (mixtureSeqDist Z s n y : ℝ) := by
  simp only [coupledLaw_apply, mixtureSeqDist_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_sum_eq_one, mul_one]

/-- **The degenerate bridge to the independent model.**  With a point-mass
latent (`ProbDistribution.constant w₀`) the coupled law collapses to the
independent product law of `NCopy.lean`: `coupledLaw Z r s n =
prodDist (r w₀)ⁿ (s w₀)ⁿ`.  The independent-stream model of rounds 3–7 is
exactly the zero-coupling fiber of the coupled model. -/
theorem coupledLaw_constant_apply (w₀ : W) (r s : W → ProbDistribution X)
    (n : ℕ) (z : (Fin n → X) × (Fin n → X)) :
    (coupledLaw (ProbDistribution.constant w₀) r s n z : ℝ)
      = (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w₀) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w₀) n) z : ℝ) := by
  simp only [coupledLaw_apply, prodDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply]
  refine (Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ w₀) ?_).trans ?_
  · intro w _ hw
    simp [ProbDistribution.constant_eq, hw.symm]
  · simp [ProbDistribution.constant_eq]

end Coupled

section LawAgnostic

variable {X : Type*} [Fintype X]

/-!
### The law-agnostic acceptance layer
-/

/-- **Master law-agnostic bound.**  Every Boolean test's expectation gap
between any two laws is at most half their TV distance — the round-5 tightness
chain (`boolGap_le_posSum` + `tvDist_eq_two_mul_posSum`) with the specific
distributions abstracted away.  Independence played no role in rounds 4–5; this
is that fact made explicit, ready for *any* joint law — coupled ones included. -/
theorem boolGap_le_half_tvDist {Y : Type*} [Fintype Y] (p q : ProbDistribution Y)
    (S : Y → Bool) :
    boolGap p q S ≤ (1 / 2) * tvDist p q := by
  rw [tvDist_eq_two_mul_posSum]
  have h : (1 / 2 : ℝ) * (2 * posSum p q) = posSum p q := by ring
  rw [h]
  exact boolGap_le_posSum p q S

/-- **Acceptance probability under an arbitrary joint law.**  `acceptProbC μ T`
is the probability that the fixed two-sequence decision rule `T` accepts, when
the pair of observed sequences is drawn from the joint law `μ` on
`(Fin n → X) × (Fin n → X)`.  The law is a parameter: independent product laws
(`acceptProbC_eq_acceptProbN`) and coupled laws (§ below) are both instances —
this is the coupling-model extension of the round-3 `acceptProbN`. -/
def acceptProbC {n : ℕ} (μ : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (T : NCopyClassicalTester X n) : ℝ :=
  ∑ z, (μ z : ℝ) * (if T z.1 z.2 then (1 : ℝ) else 0)

/-- **Bridge to the N-copy model.**  On the independent joint law the coupled
acceptance probability *is* the round-3 `acceptProbN` — one line through the
round-4 sum repackaging `acceptProbN_eq_sum_prodDist`.  The classical layers of
rounds 3–7 are the independent special case of this section's definitions. -/
theorem acceptProbC_eq_acceptProbN (p q : ProbDistribution X) (n : ℕ)
    (T : NCopyClassicalTester X n) :
    acceptProbC (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) T = acceptProbN p q n T := by
  rw [acceptProbN_eq_sum_prodDist p q n T]
  rfl

/-- **Law-agnostic tester gap bound.**  For any two joint laws `μ, ν` on the
pair-of-sequences type, every N-copy decision rule's acceptance gap is at most
half the TV distance `½ · tvDist μ ν`.  Instantiated at
`μ = coupledLaw Z r r n` (the coupled `H₀`) and `ν = coupledLaw Z r s n` (the
coupled `H₁`), this is the coupled-model tester gap bound — the entire round-5
argument reused verbatim, because it never consumed independence. -/
theorem acceptProbC_gap_le_half_tvDist {n : ℕ}
    (μ ν : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (T : NCopyClassicalTester X n) :
    acceptProbC μ T - acceptProbC ν T ≤ (1 / 2) * tvDist μ ν := by
  have h : acceptProbC μ T - acceptProbC ν T
      = boolGap μ ν (fun z : (Fin n → X) × (Fin n → X) ↦ T z.1 z.2) := by
    simp only [acceptProbC, boolGap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ (sub_mul _ _ _).symm
  rw [h]
  exact boolGap_le_half_tvDist μ ν _

end LawAgnostic

section CoupledBound

variable {W X : Type*} [Fintype W] [Fintype X]

/-!
### TV convexity and the surviving bounds
-/

/-- **TV convexity of the coupling.**  The TV distance between the coupled `H₀`
`coupledLaw Z r r n` and the coupled `H₁` `coupledLaw Z r s n` is at most the
latent mixture of the per-value paired TV distances: pointwise the difference
of two mixtures is the mixture of differences (`← Finset.sum_sub_distrib` +
`mul_sub`), the absolute value of a weighted sum is at most the weighted sum of
absolute values (`Finset.abs_sum_le_sum_abs` + weight nonnegativity), and
`Finset.sum_comm` moves the latent weight out.  Each per-`w` term is *exactly*
the round-4/5 paired independent problem on `(r w)ⁿ` vs `(s w)ⁿ`.  (Tight on
block-supported families — the numerical record, research draft §7 round 9.) -/
theorem tvDist_coupledLaw_le_sum (Z : ProbDistribution W) (r s : W → ProbDistribution X)
    (n : ℕ) :
    tvDist (coupledLaw Z r r n) (coupledLaw Z r s n)
      ≤ ∑ w, (Z w : ℝ) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n)) := by
  have hpt : ∀ z : (Fin n → X) × (Fin n → X),
      |(coupledLaw Z r r n z : ℝ) - (coupledLaw Z r s n z : ℝ)|
        ≤ ∑ w, (Z w : ℝ) * |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) z : ℝ)| := by
    intro z
    have hsub : (coupledLaw Z r r n z : ℝ) - (coupledLaw Z r s n z : ℝ)
        = ∑ w, (Z w : ℝ) * ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) z : ℝ)) := by
      simp only [coupledLaw_apply, prodDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs
      (fun w ↦ (Z w : ℝ) * ((prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) z : ℝ)
        - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) z : ℝ))) Finset.univ).trans ?_
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Prob.zero_le_coe (p := Z w))]
  calc tvDist (coupledLaw Z r r n) (coupledLaw Z r s n)
      = ∑ z : (Fin n → X) × (Fin n → X),
          |(coupledLaw Z r r n z : ℝ) - (coupledLaw Z r s n z : ℝ)| := rfl
    _ ≤ ∑ z : (Fin n → X) × (Fin n → X),
          ∑ w, (Z w : ℝ) * |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) z : ℝ)| :=
          Finset.sum_le_sum fun z _ ↦ hpt z
    _ = ∑ w, ∑ z : (Fin n → X) × (Fin n → X),
          (Z w : ℝ) * |(prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) z : ℝ)
            - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) z : ℝ)| :=
          Finset.sum_comm
    _ = ∑ w, (Z w : ℝ) * tvDist (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n))
          (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n)) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.mul_sum]
          rfl

/-- **The first controlled coupled regime: same latent, different conditionals.**
The coupled TV distance is at most the latent mixture of the per-value paired
Fuchs–van de Graaf barriers
`∑ w, Z w · 2·√(1 − B(r w, s w)^{2n})`.  The chain per latent value is exactly
round 4's `acceptProbN_gap_le` argument: product subadditivity with the shared
`(r w)ⁿ` margin cancelling (`tvDist_self`), then the sequence-type FvdG bound
`tvDist_seqDist_le`.  Independent-stream hardness survives the coupling
*whenever the latent is shared and the conditionals differ*. -/
theorem tvDist_coupledLaw_le [DecidableEq X] (Z : ProbDistribution W)
    (r s : W → ProbDistribution X) (n : ℕ) :
    tvDist (coupledLaw Z r r n) (coupledLaw Z r s n)
      ≤ ∑ w, (Z w : ℝ) * (2 * Real.sqrt
          (1 - (∑ x, Real.sqrt ((r w x : ℝ) * (s w x : ℝ))) ^ (2 * n))) := by
  refine (tvDist_coupledLaw_le_sum Z r s n).trans ?_
  refine Finset.sum_le_sum fun w _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (Prob.zero_le_coe (p := Z w))
  refine le_trans
    (tvDist_prodDist_le (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n)
      (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n)) ?_
  rw [tvDist_self, zero_add]
  exact tvDist_seqDist_le (r w) (s w) n

/-- **The coupled tester gap bound (composed).**  Every N-copy decision rule's
acceptance gap between the coupled `H₀` and the coupled `H₁` is at most the
*latent mixture of the geometric barriers*
`∑ w, Z w · √(1 − B(r w, s w)^{2n})` — the law-agnostic half-TV bound
instantiated at the coupled laws (via `acceptProbC_gap_le_half_tvDist`),
composed with `tvDist_coupledLaw_le`, the factor `½` cancelling the per-value
`2`.  In the δ-hard regime (`B(r w, s w) ≤ 1 − δ` for every latent `w`) the
round-6/7 horizon bound transfers verbatim: the mixture of barriers is at most
the barrier of the worst latent value. -/
theorem acceptProbC_coupled_gap_le [DecidableEq X] (Z : ProbDistribution W)
    (r s : W → ProbDistribution X) (n : ℕ) (T : NCopyClassicalTester X n) :
    acceptProbC (coupledLaw Z r r n) T - acceptProbC (coupledLaw Z r s n) T
      ≤ ∑ w, (Z w : ℝ) * Real.sqrt
          (1 - (∑ x, Real.sqrt ((r w x : ℝ) * (s w x : ℝ))) ^ (2 * n)) := by
  refine (acceptProbC_gap_le_half_tvDist (coupledLaw Z r r n) (coupledLaw Z r s n) T).trans ?_
  have h2 := tvDist_coupledLaw_le Z r s n
  have hrw : (1 / 2 : ℝ) * ∑ w, (Z w : ℝ) * (2 * Real.sqrt
      (1 - (∑ x, Real.sqrt ((r w x : ℝ) * (s w x : ℝ))) ^ (2 * n)))
      = ∑ w, (Z w : ℝ) * Real.sqrt
          (1 - (∑ x, Real.sqrt ((r w x : ℝ) * (s w x : ℝ))) ^ (2 * n)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq hrw

/-- **The coupled convexity chain with the shared margin collapsed exactly.**
Composing the TV convexity step with the round-10 exact product collapse
`tvDist_prodDist_left_eq`: the coupled TV distance is at most the latent
mixture of the per-value *sequence* TV distances — each per-`w` product term
of `tvDist_coupledLaw_le_sum` is exactly `tvDist ((r w)ⁿ, (s w)ⁿ)`, the shared
`(r w)ⁿ` margin cancelling with no triangle loss. -/
theorem tvDist_coupledLaw_le_mixture (Z : ProbDistribution W)
    (r s : W → ProbDistribution X) (n : ℕ) :
    tvDist (coupledLaw Z r r n) (coupledLaw Z r s n)
      ≤ ∑ w, (Z w : ℝ) * tvDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (r w) n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist (s w) n) := by
  refine (tvDist_coupledLaw_le_sum Z r s n).trans ?_
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [tvDist_prodDist_left_eq]

end CoupledBound

section CoupledAdaptive

variable {X : Type*} [Fintype X] {S : Type*} [Fintype S]

/-!
### Adaptive and randomized testers under an arbitrary joint law

The round-6 extraction is purely combinatorial: whatever the prefix-dependent
rule does, its final accept event is the plain two-sequence Boolean function
`inducedAccept R`.  That extraction never referenced the joint law, so it
transfers verbatim to *coupled* laws — the acceptance set of an adaptive
tester is still a Boolean function on the sequence-pair space, and every
law-agnostic bound of `acceptProbC` applies to it.  This section records the
transfer for the adaptive class (`acceptProbAC`), the seeded adaptive class
(`acceptProbRandAC`, round 7's strongest classical family with the law
abstracted), and the coupled instantiations.  Honest scope, exactly as rounds
6–7: fixed horizon `n`, accept-event level — the acceptance probability is
evaluated under the full-horizon joint law regardless of when the walk stops,
so early-stopping *sample savings* and adaptive *stream scheduling* (which
would genuinely change the joint law) are not analyzed.
-/

/-- **Acceptance probability of an adaptive tester under an arbitrary joint
law.**  Defined as `acceptProbC μ (inducedAccept R)`: the adaptive rule is
simulated out into its induced two-sequence Boolean function, whose
acceptance probability is then taken under `μ` — an independent product law
(`acceptProbAC_eq_acceptProbA` reduces to round 6) or a coupled one. -/
def acceptProbAC {n : ℕ} (μ : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (R : AdaptiveTester X n) : ℝ :=
  acceptProbC μ (inducedAccept R)

/-- **Bridge to the round-6 model.**  On the independent joint law the
adaptive acceptance probability under an arbitrary law *is* the round-6
`acceptProbA` — one line through the two definitional bridges
(`acceptProbC_eq_acceptProbN`, `acceptProbA_eq_acceptProbN`). -/
theorem acceptProbAC_eq_acceptProbA (p q : ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbAC (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) R
      = acceptProbA p q n R := by
  show acceptProbC (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist p n) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist q n)) (inducedAccept R)
      = acceptProbA p q n R
  rw [acceptProbC_eq_acceptProbN p q n (inducedAccept R),
    acceptProbA_eq_acceptProbN p q n R]

/-- **Adaptive testers obey the law-agnostic half-TV bound under any joint
law.**  Every adaptive tester's acceptance gap between two joint laws `μ, ν`
is at most half their TV distance — the round-9 law-agnostic bound
`acceptProbC_gap_le_half_tvDist` applied to the induced accept rule.  The
round-6 insight holds verbatim under the coupling: adaptivity does not help,
because its acceptance set is still a Boolean function on the sequence-pair
space. -/
theorem acceptProbAC_gap_le_half_tvDist {n : ℕ}
    (μ ν : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (R : AdaptiveTester X n) :
    acceptProbAC μ R - acceptProbAC ν R ≤ (1 / 2) * tvDist μ ν :=
  acceptProbC_gap_le_half_tvDist μ ν (inducedAccept R)

/-- **Adaptivity does not improve the coupled mixture-of-barriers bound.**
Every adaptive tester's acceptance gap between the coupled `H₀`
`coupledLaw Z r r n` and the coupled `H₁` `coupledLaw Z r s n` is at most the
latent mixture of geometric barriers `∑ w, Z w · √(1 − B(r w, s w)^{2n})` —
the round-9 `acceptProbC_coupled_gap_le` applied to the induced accept rule,
i.e. the round-6/7 no-help theorem transferred to the coupling layer. -/
theorem acceptProbAC_coupled_gap_le {W : Type*} [Fintype W] [DecidableEq X]
    (Z : ProbDistribution W) (r s : W → ProbDistribution X) (n : ℕ)
    (R : AdaptiveTester X n) :
    acceptProbAC (coupledLaw Z r r n) R - acceptProbAC (coupledLaw Z r s n) R
      ≤ ∑ w, (Z w : ℝ) * Real.sqrt
          (1 - (∑ x, Real.sqrt ((r w x : ℝ) * (s w x : ℝ))) ^ (2 * n)) :=
  acceptProbC_coupled_gap_le Z r s n (inducedAccept R)

/-- **Seeded adaptive testers under an arbitrary joint law** — round 7's
strongest classical family (`RandAdaptiveTester`: seed drawn before any
sample, each seed an adaptive tester) with the law abstracted from the
independent product to an arbitrary joint law. -/
def acceptProbRandAC {n : ℕ} (w : ProbDistribution S)
    (μ : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (R : RandAdaptiveTester X n S) : ℝ :=
  ∑ s, (w s : ℝ) * acceptProbAC μ (R s)

/-- **The gap of a seeded adaptive family is the seed-average of the
components' gaps** — exact linearity of the acceptance probability in the
tester (the round-7 `acceptProbRand_gap_eq` pattern at an arbitrary law). -/
theorem acceptProbRandAC_gap_eq {n : ℕ} (w : ProbDistribution S)
    (μ ν : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (R : RandAdaptiveTester X n S) :
    acceptProbRandAC w μ R - acceptProbRandAC w ν R
      = ∑ s, (w s : ℝ) * (acceptProbAC μ (R s) - acceptProbAC ν (R s)) := by
  simp only [acceptProbRandAC, mul_sub, Finset.sum_sub_distrib]

/-- **Randomization does not improve the law-agnostic half-TV bound.**  Every
seeded adaptive family's acceptance gap between two joint laws is at most half
their TV distance: the gap is a seed-average of adaptive gaps
(`acceptProbRandAC_gap_eq`), each obeys `acceptProbAC_gap_le_half_tvDist`,
and an average cannot exceed the sup (`mixture_le`). -/
theorem acceptProbRandAC_gap_le_half_tvDist {n : ℕ} (w : ProbDistribution S)
    (μ ν : ProbDistribution ((Fin n → X) × (Fin n → X)))
    (R : RandAdaptiveTester X n S) :
    acceptProbRandAC w μ R - acceptProbRandAC w ν R
      ≤ (1 / 2) * tvDist μ ν := by
  rw [acceptProbRandAC_gap_eq]
  exact mixture_le w fun s ↦ acceptProbAC_gap_le_half_tvDist μ ν (R s)

/-- **The strongest classical class at the coupled laws.**  A seeded adaptive
family — the strongest classical tester class of rounds 6–7 (seeds, adaptive
rules, early stopping) — still has its coupled acceptance gap bounded by the
latent mixture of geometric barriers: the gap is a seed-average of adaptive
coupled gaps, each at most the mixture of barriers
(`acceptProbAC_coupled_gap_le`), and an average cannot exceed the sup. -/
theorem acceptProbRandAC_coupled_gap_le {W : Type*} [Fintype W] [DecidableEq X]
    (Z : ProbDistribution W) (r s : W → ProbDistribution X) (n : ℕ)
    (w : ProbDistribution S) (R : RandAdaptiveTester X n S) :
    acceptProbRandAC w (coupledLaw Z r r n) R
      - acceptProbRandAC w (coupledLaw Z r s n) R
      ≤ ∑ w', (Z w' : ℝ) * Real.sqrt
          (1 - (∑ x, Real.sqrt ((r w' x : ℝ) * (s w' x : ℝ))) ^ (2 * n)) := by
  rw [acceptProbRandAC_gap_eq]
  exact mixture_le w fun s' ↦ acceptProbAC_coupled_gap_le Z r s n (R s')

end CoupledAdaptive

section Separation

/-!
### The separation example: coupling carries information

Binary latent, binary outcomes.  The fair latent `coinHalf` with point-mass
conditionals `ptFlip w = δ_w` makes the `H₀`-coupled law at `n = 1` the
*perfectly correlated* pair of fair coins, while the independent law with the
*same* marginals is the product of fair coins.  The two agree on both
marginals (`fairCoupling_same_marginals`) yet their joint TV distance is
exactly `1` (`tvDist_coinHalf_coupled_eq_one`): the coupling is fully visible
to a joint tester and invisible to any single-stream statistic.  This is the
exhibition of the regime the independent-stream rounds cannot control, and
the direction of the R2 hard family.
-/

/-- The canonical equivalence `Bool ≃ (Fin 1 → Bool)`: evaluate at the single
coordinate.  Used to reduce sums over `Fin 1 → Bool` to sums over `Bool`. -/
def equivFinOneBool : Bool ≃ (Fin 1 → Bool) where
  toFun b := fun _ ↦ b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun i ↦ by rw [Fin.eq_zero i]

/-- **Marginal of the independent joint law, first coordinate** (companion of
`coupledLaw_marginal_fst` for `prodDist`): summing the product law over the
second stream returns the first factor. -/
theorem prodDist_marginal_snd_eq {A B : Type*} [Fintype A] [Fintype B]
    (r : ProbDistribution A) (s : ProbDistribution B) (x : A) :
    ∑ y : B, (prodDist r s (x, y) : ℝ) = (r x : ℝ) := by
  simp only [prodDist_apply]
  rw [← Finset.mul_sum, s.normalized, mul_one]

/-- **Marginal of the independent joint law, second coordinate.** -/
theorem prodDist_marginal_fst_eq {A B : Type*} [Fintype A] [Fintype B]
    (r : ProbDistribution A) (s : ProbDistribution B) (y : B) :
    ∑ x : A, (prodDist r s (x, y) : ℝ) = (s y : ℝ) := by
  simp only [prodDist_apply]
  rw [← Finset.sum_mul, r.normalized, one_mul]

/-- The fair coin on `Bool`: the latent of the separation example. -/
def coinHalf : ProbDistribution Bool :=
  .mk' (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)

@[simp]
theorem coinHalf_apply (b : Bool) : (coinHalf b : ℝ) = 1 / 2 :=
  rfl

/-- The point-mass conditional family of the separation example: latent `w`
pins the stream law to the point mass at `w`. -/
def ptFlip (w : Bool) : ProbDistribution Bool :=
  ProbDistribution.constant w

/-- **Non-independence witness.**  Under the fair latent with point-mass
conditionals, the two-coordinate mixture marginal puts mass `1/2` on the
constant sequence `(T, T)` — an i.i.d. fair stream puts `1/4`.  The coupled
stream is *not* an independent stream: the mixture of products is not a
product.  This is the R2 substance in one evaluation. -/
theorem mixtureSeqDist_coinHalf_ne_seqDist :
    (mixtureSeqDist coinHalf ptFlip 2 (fun _ ↦ true) : ℝ)
      ≠ (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 2 (fun _ ↦ true) : ℝ) := by
  simp only [mixtureSeqDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, ptFlip, ProbDistribution.constant_eq,
    coinHalf_apply, Fin.prod_univ_two]
  norm_num

/-- **The coupled law of the separation example, evaluated.**  At `n = 1` the
fair-latent point-mass coupling is the perfectly correlated pair of fair
coins: probability `1/2` on agreeing sequence pairs, `0` on disagreeing ones. -/
theorem coupledLaw_coinHalf_one_apply (x y : Fin 1 → Bool) :
    (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)
      = if x 0 = y 0 then 1 / 2 else 0 := by
  simp only [coupledLaw_apply, Fin.prod_univ_one, ptFlip, ProbDistribution.constant_eq,
    coinHalf_apply]
  cases hxb : x 0 <;> cases hyb : y 0 <;> simp

/-- **First marginal of the example coupling.**  The first stream of the
perfectly correlated pair is marginally a fair coin — the mixture marginal
`mixtureSeqDist coinHalf ptFlip 1` is exactly the one-draw law `seqDist
coinHalf 1`. -/
theorem coupledLaw_coinHalf_marginal_fst_eq (x : Fin 1 → Bool) :
    ∑ y : Fin 1 → Bool, (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)
      = (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1 x : ℝ) := by
  rw [coupledLaw_marginal_fst]
  simp only [mixtureSeqDist_apply, ptFlip, ProbDistribution.constant_eq,
    coinHalf_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, Fin.prod_univ_one]
  cases hx : x 0 <;> simp

/-- **Second marginal of the example coupling** (symmetric twin). -/
theorem coupledLaw_coinHalf_marginal_snd_eq (y : Fin 1 → Bool) :
    ∑ x : Fin 1 → Bool, (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)
      = (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1 y : ℝ) := by
  rw [coupledLaw_marginal_snd]
  simp only [mixtureSeqDist_apply, ptFlip, ProbDistribution.constant_eq,
    coinHalf_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, Fin.prod_univ_one]
  cases hy : y 0 <;> simp

/-- **The separation: same marginals, different coupling.**  The coupled law
(perfectly correlated fair coins) and the independent law (product of fair
coins) have *identical* first and second marginals — marginal TV = 0 — yet are
different joint laws.  No single-stream statistic can distinguish them. -/
theorem fairCoupling_same_marginals :
    (∀ x : Fin 1 → Bool, ∑ y : Fin 1 → Bool, (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)
        = ∑ y : Fin 1 → Bool,
            (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (x, y) : ℝ))
    ∧ (∀ y : Fin 1 → Bool, ∑ x : Fin 1 → Bool,
          (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)
        = ∑ x : Fin 1 → Bool,
            (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (x, y) : ℝ)) := by
  constructor
  · intro x
    rw [coupledLaw_coinHalf_marginal_fst_eq, prodDist_marginal_snd_eq]
  · intro y
    rw [coupledLaw_coinHalf_marginal_snd_eq, prodDist_marginal_fst_eq]

/-- **The separation: joint TV distance exactly one.**  Despite identical
marginals, the coupled law and the independent law are at (undivided) TV
distance exactly `1`: a joint tester separating the two hypotheses
"shared-latent coupling vs independent streams, same marginals" succeeds with
certainty (the threshold tester attains `½·tvDist = ½` acceptance gap — the
law-agnostic tightness of round 5 instantiated here).  The *coupling itself*
carries information that no marginal carries — the regime where the
independent-stream bounds of rounds 3–7 say nothing, and the direction of the
R2 hard family (research draft §5.8). -/
theorem tvDist_coinHalf_coupled_eq_one :
    tvDist (coupledLaw coinHalf ptFlip ptFlip 1)
      (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1)) = 1 := by
  have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
      ∑ x : Fin 1 → Bool, F x = F (fun _ ↦ false) + F (fun _ ↦ true) := by
    intro F
    calc ∑ x : Fin 1 → Bool, F x = ∑ b : Bool, F (equivFinOneBool b) :=
          (Equiv.sum_comp equivFinOneBool F).symm
      _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
          simp [equivFinOneBool, add_comm]
  show ∑ z : (Fin 1 → Bool) × (Fin 1 → Bool),
      |(coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ)
        - (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) z : ℝ)| = 1
  rw [Fintype.sum_prod_type, hsum, hsum, hsum]
  simp only [coupledLaw_coinHalf_one_apply, prodDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply,
    coinHalf_apply, Fin.prod_univ_one]
  norm_num

end Separation

section HardFamily

/-!
### The A_ρ hard family: same marginals, explicit TV/B separation

The quantitative hard-family draft of research draft §5.8 item 6, pinned into
Lean (round 10).  At `n = 1` on the binary pair space, the **ρ-correlated pair
of fair coins** is the law `arhoDist ρ` that puts mass `(1+ρ)/4` on agreeing
pairs and `(1−ρ)/4` on disagreeing ones (`ρ ∈ [0, 1]`):

* `arhoDist_one_apply` / `arhoDist_zero_apply` — the endpoints: `ρ = 1` is
  exactly the R9 separation example's coupled law (perfectly correlated fair
  coins), `ρ = 0` exactly the independent product law with the same
  marginals.  The draft's mixture family `A_ρ = ρ·correlated + (1−ρ)·independent`
  coincides with this closed form on `[0, 1]` (checked numerically, §7).
* `arhoDist_same_marginals` — **every** member has the fair-coin marginals
  (both coordinates, at every `ρ`): the whole family lives in the
  zero-marginal-TV class — the coupling parameter is invisible to any
  single-stream statistic.
* `tvDist_arhoDist_coupled_eq_one_sub_rho` — the **exact** law:
  `TV(A_ρ, coupled) = 1 − ρ` — every one of the four pair masses differs by
  exactly `(1−ρ)/4`.
* `bhattacharyya_arhoDist_coupled_eq` — the **exact** Bhattacharyya law:
  `B(A_ρ, coupled) = √((1+ρ)/2)`.

Together: as `ρ → 1`, `TV = 1−ρ` while `1 − B = 1 − √((1+ρ)/2) ≈ (1−ρ)/4`, so
`TV/(1−B) → 4` (the numerical record, §7 round 10) — the family approaches
indistinguishability at *quarter speed* in `1 − B` relative to TV, sitting at
the loose edge of the lower FvdG `2(1−B) ≤ TV`.  These are the formal
building blocks of the copy-complexity hard family the mixed-likelihood route needs.
-/

/-- **The ρ-correlated pair of fair coins** (`A_ρ`, research draft §5.8 item
6): on `(Fin 1 → Bool) × (Fin 1 → Bool)`, mass `(1+ρ)/4` on agreeing pairs
and `(1−ρ)/4` on disagreeing ones (`ρ ∈ [0,1]` — the hypotheses make the
masses nonnegative; the normalization `2·(1+ρ)/4 + 2·(1−ρ)/4 = 1` holds for
every `ρ`).  `ρ = 1` is the perfectly correlated pair, `ρ = 0` the independent
one; the coupling parameter is exactly what single-stream statistics cannot
see (`arhoDist_same_marginals`). -/
def arhoDist (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1) :
    ProbDistribution ((Fin 1 → Bool) × (Fin 1 → Bool)) :=
  .mk' (fun z ↦ if z.1 0 = z.2 0 then (1 + ρ) / 4 else (1 - ρ) / 4)
    (fun z ↦ by
      show 0 ≤ if z.1 0 = z.2 0 then (1 + ρ) / 4 else (1 - ρ) / 4
      by_cases hz : z.1 0 = z.2 0
      · rw [if_pos hz]; exact div_nonneg (by linarith) (by norm_num)
      · rw [if_neg hz]; exact div_nonneg (by linarith) (by norm_num))
    (by
      have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
          ∑ x : Fin 1 → Bool, F x = F (fun _ ↦ false) + F (fun _ ↦ true) := by
        intro F
        calc ∑ x : Fin 1 → Bool, F x = ∑ b : Bool, F (equivFinOneBool b) :=
              (Equiv.sum_comp equivFinOneBool F).symm
          _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
              simp [equivFinOneBool, add_comm]
      show ∑ z : (Fin 1 → Bool) × (Fin 1 → Bool),
          (if z.1 0 = z.2 0 then (1 + ρ) / 4 else (1 - ρ) / 4) = 1
      rw [Fintype.sum_prod_type, hsum, hsum, hsum]
      norm_num
      ring)

/-- The ρ-correlated pair evaluated at a pair of one-letter sequences
(definitional unfolding of the `mk'` construction). -/
@[simp]
theorem arhoDist_apply (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1)
    (z : (Fin 1 → Bool) × (Fin 1 → Bool)) :
    (arhoDist ρ h1 h2 z : ℝ)
      = if z.1 0 = z.2 0 then (1 + ρ) / 4 else (1 - ρ) / 4 :=
  rfl

/-- **Endpoint `ρ = 1`: the perfectly correlated coupling.**  `arhoDist 1` is
exactly the R9 separation example's coupled law `coupledLaw coinHalf ptFlip
ptFlip 1` — the `ρ → 1` end of the family is the correlated extreme. -/
theorem arhoDist_one_apply (z : (Fin 1 → Bool) × (Fin 1 → Bool)) :
    (arhoDist 1 (by norm_num) (by norm_num) z : ℝ)
      = (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ) := by
  rw [arhoDist_apply, coupledLaw_coinHalf_one_apply]
  split_ifs <;> norm_num

/-- **Endpoint `ρ = 0`: the independent product law.**  `arhoDist 0` is
exactly the independent law with the *same* fair-coin marginals — the other
end of the family is the product extreme, and the whole segment between the
two extremes keeps the marginals fixed (`arhoDist_same_marginals`). -/
theorem arhoDist_zero_apply (z : (Fin 1 → Bool) × (Fin 1 → Bool)) :
    (arhoDist 0 (by norm_num) (by norm_num) z : ℝ)
      = (prodDist (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1) z : ℝ) := by
  simp only [arhoDist_apply, prodDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, coinHalf_apply,
    Fin.prod_univ_one]
  split_ifs <;> norm_num

/-- **First marginal of `A_ρ` is the fair coin** — for every `ρ`, summing out
the second stream leaves the one-draw fair-coin law. -/
theorem arhoDist_marginal_fst_eq (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1)
    (x : Fin 1 → Bool) :
    ∑ y : Fin 1 → Bool, (arhoDist ρ h1 h2 (x, y) : ℝ)
      = (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1 x : ℝ) := by
  have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
      ∑ y : Fin 1 → Bool, F y = F (fun _ ↦ false) + F (fun _ ↦ true) := by
    intro F
    calc ∑ y : Fin 1 → Bool, F y = ∑ b : Bool, F (equivFinOneBool b) :=
          (Equiv.sum_comp equivFinOneBool F).symm
      _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
          simp [equivFinOneBool, add_comm]
  rw [hsum (fun y ↦ (arhoDist ρ h1 h2 (x, y) : ℝ))]
  simp only [arhoDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, coinHalf_apply, Fin.prod_univ_one]
  have hbool : ∀ b : Bool, (if b = false then (1 + ρ) / 4 else (1 - ρ) / 4)
      + (if b = true then (1 + ρ) / 4 else (1 - ρ) / 4) = 1 / 2 := by
    intro b
    cases b <;> norm_num <;> ring
  exact hbool (x 0)

/-- **Second marginal of `A_ρ` is the fair coin** (symmetric twin). -/
theorem arhoDist_marginal_snd_eq (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1)
    (y : Fin 1 → Bool) :
    ∑ x : Fin 1 → Bool, (arhoDist ρ h1 h2 (x, y) : ℝ)
      = (Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist coinHalf 1 y : ℝ) := by
  have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
      ∑ x : Fin 1 → Bool, F x = F (fun _ ↦ false) + F (fun _ ↦ true) := by
    intro F
    calc ∑ x : Fin 1 → Bool, F x = ∑ b : Bool, F (equivFinOneBool b) :=
          (Equiv.sum_comp equivFinOneBool F).symm
      _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
          simp [equivFinOneBool, add_comm]
  rw [hsum (fun x ↦ (arhoDist ρ h1 h2 (x, y) : ℝ))]
  simp only [arhoDist_apply, Qatlib.Concepts.MixedFidelity.FidelityMetric.seqDist_apply, coinHalf_apply, Fin.prod_univ_one]
  have hbool : ∀ b : Bool, (if false = b then (1 + ρ) / 4 else (1 - ρ) / 4)
      + (if true = b then (1 + ρ) / 4 else (1 - ρ) / 4) = 1 / 2 := by
    intro b
    cases b <;> norm_num <;> ring
  exact hbool (y 0)

/-- **The whole family has the fair-coin marginals.**  Every `A_ρ` — from the
independent endpoint to the correlated one — has both marginals equal to the
coupled endpoint's (the fair coin, by the round-9
`fairCoupling_same_marginals`): the coupling parameter `ρ` is invisible to
any single-stream statistic, and the family lives in the zero-marginal-TV
class against the coupled endpoint at every `ρ`. -/
theorem arhoDist_same_marginals (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1) :
    (∀ x : Fin 1 → Bool, ∑ y : Fin 1 → Bool, (arhoDist ρ h1 h2 (x, y) : ℝ)
        = ∑ y : Fin 1 → Bool,
            (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ))
    ∧ (∀ y : Fin 1 → Bool, ∑ x : Fin 1 → Bool, (arhoDist ρ h1 h2 (x, y) : ℝ)
        = ∑ x : Fin 1 → Bool,
            (coupledLaw coinHalf ptFlip ptFlip 1 (x, y) : ℝ)) := by
  constructor
  · intro x
    rw [arhoDist_marginal_fst_eq ρ h1 h2 x, coupledLaw_coinHalf_marginal_fst_eq x]
  · intro y
    rw [arhoDist_marginal_snd_eq ρ h1 h2 y, coupledLaw_coinHalf_marginal_snd_eq y]

/-- **The exact TV law of the family: `TV(A_ρ, coupled) = 1 − ρ`.**  Each of
the four pair masses of `A_ρ` differs from the coupled endpoint's by exactly
`(1−ρ)/4` (agreeing: `|(1+ρ)/4 − 1/2|`; disagreeing: `|(1−ρ)/4 − 0|`), so the
undivided TV distance is exactly `1 − ρ` — from `2` at a hypothetical
anti-correlated extreme, through `1` at the independent endpoint (the R9
separation value), down to `0` at the coupled endpoint itself. -/
theorem tvDist_arhoDist_coupled_eq_one_sub_rho (ρ : ℝ) (h1 : 0 ≤ ρ)
    (h2 : ρ ≤ 1) :
    tvDist (arhoDist ρ h1 h2) (coupledLaw coinHalf ptFlip ptFlip 1) = 1 - ρ := by
  have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
      ∑ x : Fin 1 → Bool, F x = F (fun _ ↦ false) + F (fun _ ↦ true) := by
    intro F
    calc ∑ x : Fin 1 → Bool, F x = ∑ b : Bool, F (equivFinOneBool b) :=
          (Equiv.sum_comp equivFinOneBool F).symm
      _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
          simp [equivFinOneBool, add_comm]
  have hpt : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool),
      |(arhoDist ρ h1 h2 z : ℝ) - (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ)|
        = (1 - ρ) / 4 := by
    intro z
    rw [arhoDist_apply, coupledLaw_coinHalf_one_apply]
    by_cases hz : z.1 0 = z.2 0
    · rw [if_pos hz, if_pos hz,
        abs_of_nonpos (by have := h2; linarith : ((1 + ρ) / 4 : ℝ) - 1 / 2 ≤ 0)]
      ring
    · rw [if_neg hz, if_neg hz,
        abs_of_nonneg (by have := h2; linarith : (0 : ℝ) ≤ (1 - ρ) / 4 - 0)]
      ring
  show ∑ z : (Fin 1 → Bool) × (Fin 1 → Bool),
      |(arhoDist ρ h1 h2 z : ℝ) - (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ)|
        = 1 - ρ
  rw [Fintype.sum_prod_type, hsum, hsum, hsum,
    hpt (fun _ ↦ false, fun _ ↦ false),
    hpt (fun _ ↦ false, fun _ ↦ true),
    hpt (fun _ ↦ true, fun _ ↦ false),
    hpt (fun _ ↦ true, fun _ ↦ true)]
  ring

/-- **The exact Bhattacharyya law of the family:
`B(A_ρ, coupled) = √((1+ρ)/2)`.**  Only the two agreeing atoms contribute
(`A_ρ · coupled` vanishes on the disagreeing ones), each `√((1+ρ)/8)`, and
`2·√((1+ρ)/8) = √((1+ρ)/2)` (`(1+ρ)/8 = ((1+ρ)/2)/4`, the square root of a
quotient splitting, `√4 = 2`).  With `TV = 1 − ρ` exact, this pins the
quarter-speed separation: `TV/(1−B) → 4` as `ρ → 1` (numerical record, §7
round 10). -/
theorem bhattacharyya_arhoDist_coupled_eq (ρ : ℝ) (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1) :
    ∑ z : (Fin 1 → Bool) × (Fin 1 → Bool),
        Real.sqrt ((arhoDist ρ h1 h2 z : ℝ)
          * (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ))
      = Real.sqrt ((1 + ρ) / 2) := by
  have hsum : ∀ F : (Fin 1 → Bool) → ℝ,
      ∑ x : Fin 1 → Bool, F x = F (fun _ ↦ false) + F (fun _ ↦ true) := by
    intro F
    calc ∑ x : Fin 1 → Bool, F x = ∑ b : Bool, F (equivFinOneBool b) :=
          (Equiv.sum_comp equivFinOneBool F).symm
      _ = F (fun _ ↦ false) + F (fun _ ↦ true) := by
          simp [equivFinOneBool, add_comm]
  have hagree : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool), z.1 0 = z.2 0 →
      Real.sqrt ((arhoDist ρ h1 h2 z : ℝ)
        * (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ))
        = Real.sqrt ((1 + ρ) / 8) := by
    intro z hz
    rw [arhoDist_apply, coupledLaw_coinHalf_one_apply, if_pos hz, if_pos hz,
      show (1 + ρ) / 4 * (1 / 2) = (1 + ρ) / 8 from by ring]
  have hdis : ∀ z : (Fin 1 → Bool) × (Fin 1 → Bool), ¬ z.1 0 = z.2 0 →
      Real.sqrt ((arhoDist ρ h1 h2 z : ℝ)
        * (coupledLaw coinHalf ptFlip ptFlip 1 z : ℝ)) = 0 := by
    intro z hz
    rw [arhoDist_apply, coupledLaw_coinHalf_one_apply, if_neg hz, if_neg hz,
      mul_zero, Real.sqrt_zero]
  have hkey : 2 * Real.sqrt ((1 + ρ) / 8) = Real.sqrt ((1 + ρ) / 2) := by
    rw [show (1 + ρ) / 8 = ((1 + ρ) / 2) / 4 from by ring,
      Real.sqrt_div (by linarith : (0 : ℝ) ≤ (1 + ρ) / 2) 4,
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [Fintype.sum_prod_type, hsum, hsum, hsum,
    hagree (fun _ ↦ false, fun _ ↦ false) (by simp),
    hdis (fun _ ↦ false, fun _ ↦ true) (by simp),
    hdis (fun _ ↦ true, fun _ ↦ false) (by simp),
    hagree (fun _ ↦ true, fun _ ↦ true) (by simp)]
  linarith [hkey]

end HardFamily

end Qatlib.FidelityTestingAdaptivity
