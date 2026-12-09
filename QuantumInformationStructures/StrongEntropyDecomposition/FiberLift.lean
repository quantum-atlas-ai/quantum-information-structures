module

public import Qatlib.Concepts.FiniteProb.RelativeEntropy.FiniteRelativeEntropyChain
import Mathlib.Tactic.Linarith

/-!

# Classical fiber lift for a finite conditioning alphabet

The two-variable inequality on one classical fiber is an input, not a theorem
of this file. When every fiber obeys the same factor `1 + δ`, the chain rule
lifts that hypothesis to Capel's conditional comparison on `ACD`.

`D` is the conditioning alphabet. It may have more than one point. The `B`
system is not present: data processing that removes `B` stays outside this
interface. The symmetric exponential family is not used.
-/

@[expose] public section

namespace QuantumInformationStructures.StrongEntropyDecomposition

set_option autoImplicit false

open Finset Real
open Qatlib.Concepts.FiniteProb.RelativeEntropy

variable {D : Type*} [Fintype D]

/-- The weighted fiber bound is the marginal form recorded for nonempty `D`. -/
theorem marginal_from_fiber_bounds (δ jD jAD jCD jACD : ℝ) (w a c j : D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, a d + c d ≤ (1 + δ) * j d)
    (hAD : jAD = jD + ∑ d, w d * a d) (hCD : jCD = jD + ∑ d, w d * c d)
    (hACD : jACD = jD + ∑ d, w d * j d) :
    jAD + jCD ≤ (1 + δ) * jACD + (1 - δ) * jD := by
  have hsum := weighted_fiber_bounds δ w a c j hw hf
  have hA : ∑ d, w d * a d = jAD - jD := by linarith
  have hC : ∑ d, w d * c d = jCD - jD := by linarith
  have hJ : ∑ d, w d * j d = jACD - jD := by linarith
  rw [hA, hC, hJ] at hsum
  linarith

/-- The same identities are Capel's conditional comparison on `ACD`. -/
theorem conditional_from_fiber_bounds (δ jD jAD jCD jACD : ℝ) (w a c j : D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, a d + c d ≤ (1 + δ) * j d)
    (hAD : jAD = jD + ∑ d, w d * a d) (hCD : jCD = jD + ∑ d, w d * c d)
    (hACD : jACD = jD + ∑ d, w d * j d) :
    (1 - δ) * (jACD - jD) ≤ (jACD - jCD) + (jACD - jAD) := by
  have hmarg := marginal_from_fiber_bounds δ jD jAD jCD jACD w a c j hw hf hAD hCD hACD
  linarith

/-- If every classical slice satisfies the two-variable bound, the conditional
comparison on `ACD` follows. The three joints may be the `AD`, `CD`, and `ACD`
marginals of one positive distribution; only their slice masses are required
to agree. -/
theorem classical_fiber_to_global
    {XA XC XJ : Type*} [Fintype XA] [Fintype XC] [Fintype XJ]
    [Nonempty XA] [Nonempty XC] [Nonempty XJ]
    (δ : ℝ)
    (αA βA : D → XA → ℝ) (αC βC : D → XC → ℝ) (αJ βJ : D → XJ → ℝ)
    (hαA : ∀ d x, 0 < αA d x) (hβA : ∀ d x, 0 < βA d x)
    (hαC : ∀ d x, 0 < αC d x) (hβC : ∀ d x, 0 < βC d x)
    (hαJ : ∀ d x, 0 < αJ d x) (hβJ : ∀ d x, 0 < βJ d x)
    (hαAC : ∀ d, sliceMass αC d = sliceMass αA d)
    (hαAJ : ∀ d, sliceMass αJ d = sliceMass αA d)
    (hβAC : ∀ d, sliceMass βC d = sliceMass βA d)
    (hβAJ : ∀ d, sliceMass βJ d = sliceMass βA d)
    (hf : ∀ d,
      kl (sliceCond αA d) (sliceCond βA d) +
          kl (sliceCond αC d) (sliceCond βC d) ≤
        (1 + δ) * kl (sliceCond αJ d) (sliceCond βJ d)) :
    (1 - δ) * (kl (fun p : D × XJ => αJ p.1 p.2) (fun p => βJ p.1 p.2) -
        kl (sliceMass αA) (sliceMass βA)) ≤
      (kl (fun p : D × XJ => αJ p.1 p.2) (fun p => βJ p.1 p.2) -
          kl (fun p : D × XC => αC p.1 p.2) (fun p => βC p.1 p.2)) +
        (kl (fun p : D × XJ => αJ p.1 p.2) (fun p => βJ p.1 p.2) -
          kl (fun p : D × XA => αA p.1 p.2) (fun p => βA p.1 p.2)) := by
  set jD := kl (sliceMass αA) (sliceMass βA)
  set jAD := kl (fun p : D × XA => αA p.1 p.2) (fun p => βA p.1 p.2)
  set jCD := kl (fun p : D × XC => αC p.1 p.2) (fun p => βC p.1 p.2)
  set jACD := kl (fun p : D × XJ => αJ p.1 p.2) (fun p => βJ p.1 p.2)
  set fiberA : D → ℝ := fun d => kl (sliceCond αA d) (sliceCond βA d)
  set fiberC : D → ℝ := fun d => kl (sliceCond αC d) (sliceCond βC d)
  set fiberJ : D → ℝ := fun d => kl (sliceCond αJ d) (sliceCond βJ d)
  have hw : ∀ d, 0 ≤ sliceMass αA d := fun d => (sliceMass_pos αA hαA d).le
  have hAD : jAD = jD + ∑ d, sliceMass αA d * fiberA d := by
    unfold jAD jD fiberA
    exact kl_chain αA βA hαA hβA
  have hCD : jCD = jD + ∑ d, sliceMass αA d * fiberC d := by
    have hchain := kl_chain αC βC hαC hβC
    have hklD : kl (sliceMass αC) (sliceMass βC) = jD := by
      unfold jD kl
      refine sum_congr rfl fun d _ => ?_
      rw [hαAC d, hβAC d]
    have hsum : ∑ d, sliceMass αC d * fiberC d = ∑ d, sliceMass αA d * fiberC d := by
      refine sum_congr rfl fun d _ => ?_
      rw [hαAC d]
    calc
      jCD = kl (sliceMass αC) (sliceMass βC) + ∑ d, sliceMass αC d * fiberC d := by
        unfold jCD fiberC
        exact hchain
      _ = jD + ∑ d, sliceMass αA d * fiberC d := by rw [hklD, hsum]
  have hACD : jACD = jD + ∑ d, sliceMass αA d * fiberJ d := by
    have hchain := kl_chain αJ βJ hαJ hβJ
    have hklD : kl (sliceMass αJ) (sliceMass βJ) = jD := by
      unfold jD kl
      refine sum_congr rfl fun d _ => ?_
      rw [hαAJ d, hβAJ d]
    have hsum : ∑ d, sliceMass αJ d * fiberJ d = ∑ d, sliceMass αA d * fiberJ d := by
      refine sum_congr rfl fun d _ => ?_
      rw [hαAJ d]
    calc
      jACD = kl (sliceMass αJ) (sliceMass βJ) + ∑ d, sliceMass αJ d * fiberJ d := by
        unfold jACD fiberJ
        exact hchain
      _ = jD + ∑ d, sliceMass αA d * fiberJ d := by rw [hklD, hsum]
  exact conditional_from_fiber_bounds δ jD jAD jCD jACD (sliceMass αA)
    fiberA fiberC fiberJ hw hf hAD hCD hACD

end QuantumInformationStructures.StrongEntropyDecomposition
