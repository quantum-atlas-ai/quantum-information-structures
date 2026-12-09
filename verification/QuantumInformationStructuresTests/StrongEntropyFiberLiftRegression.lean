module

import QuantumInformationStructures.StrongEntropyDecomposition.FiberLift

/-! Check the KL chain rule and the Capel comparison with a conditioning bit. -/

set_option autoImplicit false

open QuantumInformationStructures.StrongEntropyDecomposition
open Qatlib.Concepts.FiniteProb.RelativeEntropy
open scoped BigOperators

example {X : Type*} [Fintype X] [Nonempty X]
    (p q : Fin 2 → X → ℝ) (hp : ∀ d x, 0 < p d x) (hq : ∀ d x, 0 < q d x) :
    kl (fun z : Fin 2 × X => p z.1 z.2) (fun z => q z.1 z.2) =
      kl (sliceMass p) (sliceMass q) +
        ∑ d, sliceMass p d * kl (sliceCond p d) (sliceCond q d) :=
  kl_chain p q hp hq

example
    {A C J : Type*} [Fintype A] [Fintype C] [Fintype J]
    [Nonempty A] [Nonempty C] [Nonempty J]
    (δ : ℝ)
    (pA qA : Fin 2 → A → ℝ) (pC qC : Fin 2 → C → ℝ) (pJ qJ : Fin 2 → J → ℝ)
    (hpA : ∀ d x, 0 < pA d x) (hqA : ∀ d x, 0 < qA d x)
    (hpC : ∀ d x, 0 < pC d x) (hqC : ∀ d x, 0 < qC d x)
    (hpJ : ∀ d x, 0 < pJ d x) (hqJ : ∀ d x, 0 < qJ d x)
    (hpAC : ∀ d, sliceMass pC d = sliceMass pA d)
    (hpAJ : ∀ d, sliceMass pJ d = sliceMass pA d)
    (hqAC : ∀ d, sliceMass qC d = sliceMass qA d)
    (hqAJ : ∀ d, sliceMass qJ d = sliceMass qA d)
    (hFiber : ∀ d,
      kl (sliceCond pA d) (sliceCond qA d) +
          kl (sliceCond pC d) (sliceCond qC d) ≤
        (1 + δ) * kl (sliceCond pJ d) (sliceCond qJ d)) :
    (1 - δ) * (kl (fun z : Fin 2 × J => pJ z.1 z.2) (fun z => qJ z.1 z.2) -
        kl (sliceMass pA) (sliceMass qA)) ≤
      (kl (fun z : Fin 2 × J => pJ z.1 z.2) (fun z => qJ z.1 z.2) -
          kl (fun z : Fin 2 × C => pC z.1 z.2) (fun z => qC z.1 z.2)) +
        (kl (fun z : Fin 2 × J => pJ z.1 z.2) (fun z => qJ z.1 z.2) -
          kl (fun z : Fin 2 × A => pA z.1 z.2) (fun z => qA z.1 z.2)) :=
  classical_fiber_to_global δ pA qA pC qC pJ qJ
    hpA hqA hpC hqC hpJ hqJ hpAC hpAJ hqAC hqAJ hFiber
