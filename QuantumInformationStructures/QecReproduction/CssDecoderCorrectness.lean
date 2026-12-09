module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Finite-weight correctness of CSS decoding

This file records the abstract distance-to-correctness step for CSS codes,
reusing the frozen `CssData`, syndrome, distance and minimum-weight decoder
interfaces.

If two Pauli errors have the same `Hx` and `Hz` syndrome and both have weight
at most `t`, then their sum has zero syndrome and weight at most `2t`.  When
`2t < cssDistance c`, that sum cannot be a non-stabilizer logical, so it lies
in the CSS stabilizer row spaces.  The minimum-weight decoder `clause1Prog` gets the
same conclusion for every error of weight at most `t`.

This is a finite-weight distance guarantee, not a decoder implementation,
efficiency claim, threshold theorem or a new distance proof.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

/-- Two weight-`t` errors with the same CSS syndrome differ by a stabilizer
when the distance is at least `2t+1`. -/
theorem css_sameSyndrome_stabilizer_of_weight_le
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat) (e e' : PauliLabel ι)
    (hX : c.hX *ᵥ e'.2 = c.hX *ᵥ e.2)
    (hZ : c.hZ *ᵥ e'.1 = c.hZ *ᵥ e.1)
    (he : pauliWeight e.1 e.2 ≤ t)
    (he' : pauliWeight e'.1 e'.2 ≤ t)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c) :
    IsStabilizerLabel c (e.1 + e'.1, e.2 + e'.2) := by
  have hsyn : pauliSyndrome c (e.1 + e'.1, e.2 + e'.2) = (0, 0) := by
    apply Prod.ext
    · show c.hX *ᵥ (e.2 + e'.2) = 0
      rw [Matrix.mulVec_add, hX, binary_add_self]
    · show c.hZ *ᵥ (e.1 + e'.1) = 0
      rw [Matrix.mulVec_add, hZ, binary_add_self]
  have hw : pauliWeight (e.1 + e'.1) (e.2 + e'.2) ≤ 2 * t := by
    have h := pauliWeight_add_le e.1 e'.1 e.2 e'.2
    omega
  exact isStabilizerLabel_of_syndrome_zero c t
    (e.1 + e'.1, e.2 + e'.2) hsyn hw hd

/-- The minimum-weight CSS decoder corrects every error of weight at most `t`
when `cssDistance c ≥ 2t+1`. -/
theorem css_minWeightDecoder_correctsUpTo
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c) :
    CorrectsUpTo (clause1Prog c) t :=
  clause1Prog_correctsUpTo c t hd

/-- Pointwise form of `css_minWeightDecoder_correctsUpTo`: the residual after
minimum-weight decoding is a stabilizer for every error of weight at most `t`. -/
theorem css_minWeightDecoder_residual_stabilizer
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c)
    (e : PauliLabel ι) (he : pauliWeight e.1 e.2 ≤ t) :
    IsStabilizerLabel c (residualLabel (clause1Prog c) e) :=
  css_minWeightDecoder_correctsUpTo c t hd e he

end QecReproduction
