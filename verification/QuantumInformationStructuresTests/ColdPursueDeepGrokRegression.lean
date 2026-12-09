module

import Qatlib.Concepts.FiniteProb.RelativeEntropy.FiniteConditionalEnergy
import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
import QuantumInformationStructures.AbsolutePptSpectrum.BoundarySegment
import QuantumInformationStructures.AbsolutePptSpectrum.CardDeterminant
import QuantumInformationStructures.AbsolutePptSpectrum.CardProperMinors
import QuantumInformationStructures.AbsolutePptSpectrum.ConjunctionGap
import QuantumInformationStructures.AbsolutePptSpectrum.CriticalKernel
import QuantumInformationStructures.AbsolutePptSpectrum.OuterRepresentative
import QuantumInformationStructures.AbsolutePptSpectrum.TripleKernel
import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneKernel
import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneOneKernel
import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneOneState
import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneState
import QuantumInformationStructures.AbsolutePptSpectrum.ZeroTail
import QuantumInformationStructures.ReeQubitFormula.ForwardSlice
import QuantumInformationStructures.StrongEntropyDecomposition.CommutingFinite

set_option autoImplicit false

section Spectrum

open Matrix QuantumInformationStructures.AbsolutePptSpectrum

example : quad3 (hildebrandSecond gapSpectrum) (-5) (-2) (-1) = -860 / 100001 :=
  gap_second_quad

example (v : Fin 9 → ℚ) : 0 ≤ v ⬝ᵥ partialTranspose9 twoOneOneRho *ᵥ v := by
  rw [← twoOneOnePt_eq_partialTranspose]
  exact twoOneOnePt_nonneg v

end Spectrum

section Entropy

open Finset QuantumInformationStructures.StrongEntropyDecomposition
open Qatlib.Concepts.FiniteProb.RelativeEntropy

example {A C : Type*} [Fintype A] [Fintype C] (R : PairRef A C) (k : A → C → ℝ)
    (hk : ∑ a, ∑ c, mass R a c * k a c = 0) :
    energyA R k + energyC R k ≤ (1 + R.defect) * energy R k :=
  conditionalEnergy_le R k hk

example {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    0 ≤ symExpL d s :=
  symExpL_nonneg hd0 hd1 hs

end Entropy

section ForwardREE

open QuantumInformationStructures.ReeQubitFormula

example : rho = sigma - frechetW := rho_eq_sigma_sub_frechetW

example : kernelWitness * sigmaDeformed ≠ sigmaDeformed * kernelWitness :=
  deformed_commutator_ne_zero

end ForwardREE
