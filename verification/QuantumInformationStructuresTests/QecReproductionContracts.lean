import QuantumInformationStructures.Concepts.QecReproduction.ChannelCPComposition
import QuantumInformationStructures.QecReproduction.CssDecoderCorrectness
import QuantumInformationStructures.QecReproduction.RotatedSurfaceGeneral
import QuantumInformationStructures.QecReproduction.Shor9Syndrome
import QuantumInformationStructures.QecReproduction.SlabWeightFourGeneralLz
import QuantumInformationStructures.QecReproduction.SlabZDistantThree
import QuantumInformationStructures.QecReproduction.SyndromeFaultCounterexample
import QuantumInformationStructures.QecReproduction.ToricGeneralWinding
import QuantumInformationStructuresTests.QecReproduction.GeneratedFromCertificates

/-!
# Independent consumers of the QEC reproduction contracts

The expected types below retain the source binders, dimensional restrictions,
syndrome equations, weight assumptions and logical-subspace hypotheses. Each
consumer applies an adopted proof rather than recomputing its implementation.

The toric/rotated results use the locked CSS interfaces. The channel results
use finite real matrices and the source quadratic-form predicate `IsPSD`.
The Shor examples cover the two encoded states and block-level error states;
they do not assert pairwise orthogonality of all nine 512-dimensional error
states or a recovery circuit. The slab structural hypothesis involving the
transpose of `olHz` is preserved literally, without identifying it with the
standard X-stabilizer quotient. The ancillary-fault example retains the
source Boolean/Pauli-X model and its explicit finite residual predicate.
-/

set_option autoImplicit false

open scoped BigOperators
open QecReproduction
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QuantumInformationStructuresTests.QecReproductionContracts

/-! ## Positive-size toric model and odd-size rotated model -/

example (L : Nat) [NeZero L] :
    (tB L).rank = L * L - 1 :=
  QecReproduction.rank_tB_eq L

example (L : Nat) [NeZero L] :
    (tF L).rank = L * L - 1 :=
  QecReproduction.rank_tF_eq L

example (L : Nat) [NeZero L] :
    cssDistance (toricData L) = (L : ℕ∞) :=
  QecReproduction.toric_cssDistance_eq L

example {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (d * d - 1) / 2 ∧
      (rotHz d).rank = (d * d - 1) / 2 :=
  QecReproduction.rank_rotHx_rotHz_eq_half hd

example {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    cssDistance (rotatedCssData d (Nat.odd_iff.mpr hd)) = (d : ℕ∞) :=
  QecReproduction.rotatedCssData_cssDistance_eq hd

example {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotatedCssData d (Nat.odd_iff.mpr hd)).numQubits = d * d ∧
    (rotatedCssData d (Nat.odd_iff.mpr hd)).encodedQubits = 1 ∧
    cssDistance (rotatedCssData d (Nat.odd_iff.mpr hd)) = (d : ℕ∞) :=
  QecReproduction.rotated_surface_parameters hd

-- This is the abstract minimum-weight guarantee; it specifies no efficient
-- decoder implementation, circuit noise model or threshold.
example {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    CorrectsUpTo (clause1Prog (rotatedCssData d (Nat.odd_iff.mpr hd))) (d / 2) :=
  QecReproduction.rotated_minWeightDecoder_correctsUpTo hd

/-! ## CSS syndrome and minimum-weight decoder hypotheses -/

example
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat) (e e' : PauliLabel ι)
    (hX : c.hX *ᵥ e'.2 = c.hX *ᵥ e.2)
    (hZ : c.hZ *ᵥ e'.1 = c.hZ *ᵥ e.1)
    (he : pauliWeight e.1 e.2 ≤ t)
    (he' : pauliWeight e'.1 e'.2 ≤ t)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c) :
    IsStabilizerLabel c (e.1 + e'.1, e.2 + e'.2) :=
  QecReproduction.css_sameSyndrome_stabilizer_of_weight_le
    c t e e' hX hZ he he' hd

example
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c) :
    CorrectsUpTo (clause1Prog c) t :=
  QecReproduction.css_minWeightDecoder_correctsUpTo c t hd

example
    {ι κX κZ : Type} [Fintype ι] [Fintype κX] [Fintype κZ]
    [DecidableEq ι] [DecidableEq κX] [DecidableEq κZ]
    (c : CssData ι κX κZ) (t : Nat)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance c)
    (e : PauliLabel ι) (he : pauliWeight e.1 e.2 ≤ t) :
    IsStabilizerLabel c (residualLabel (clause1Prog c) e) :=
  QecReproduction.css_minWeightDecoder_residual_stabilizer c t hd e he

/-! ## Finite real Kraus composition and Choi matrices

The dimensions `Fin 2` and `Fin 4`, the order `B_j * A_i`, and both Kraus
completeness premises in the normalized trace contract are explicit. No
general CP/Choi/Stinespring equivalence is asserted.
-/

section Channels

open QecReproduction.PovmAxioms
open QecReproduction.QuantumChannelKraus
open QecReproduction.ChannelCompletelyPositive
open QecReproduction.ChannelChoi

example {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Matrix (Fin 4) (Fin 4) ℝ) (hρ : IsPSD ρ) :
    IsPSD (∑ i, idApply (comp A B i) ρ) :=
  QecReproduction.ChannelCPComposition.comp_CP_2qubit A B ρ hρ

example {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (choi (comp A B)).trace =
      ∑ i : Fin (k * l), ∑ a : Fin 2, ∑ b : Fin 2,
        ((comp A B) i) a b * ((comp A B) i) a b :=
  QecReproduction.ChannelCPComposition.choi_trace_comp A B

example {k l : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    (choiNormalized (comp A B)).trace = 1 :=
  QecReproduction.ChannelCPComposition.choiNormalized_trace_one_comp A B hA hB

example {k : Nat} (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    IsPSD (choi A) :=
  QecReproduction.ChannelChoi.choi_isPSD A

end Channels

/-! ## Shor encoded-state and single-X syndrome coverage -/

section Shor

open QecReproduction.Shor9EncodedStates
open QecReproduction.Shor9PauliAction
open QecReproduction.Shor9Syndrome

example : normSq512 shor0 = 1 :=
  QecReproduction.Shor9EncodedStates.shor0_normSq

example : normSq512 shor1 = 1 :=
  QecReproduction.Shor9EncodedStates.shor1_normSq

-- Orthogonality of the two codewords is already a 512-dimensional result.
-- The residual concerns the nine error states and their tensor-factor bridge.
example : inner512 shor0 shor1 = 0 :=
  QecReproduction.Shor9EncodedStates.shor0_orthogonal_shor1

example (g : Fin 8) : stabilizerOp g shor0 = shor0 :=
  QecReproduction.Shor9PauliAction.shor0_stabilizer_eigen g

example (g : Fin 8) : stabilizerOp g shor1 = shor1 :=
  QecReproduction.Shor9PauliAction.shor1_stabilizer_eigen g

example : Function.Injective XerrorSyndrome :=
  QecReproduction.Shor9Syndrome.XerrorSyndrome_injective

example (q r : Fin 3) (h : q ≠ r) :
    inner8 (Xop8 q blockPlus) (Xop8 r blockPlus) = 0 :=
  QecReproduction.Shor9Syndrome.blockPlus_Xop8_Xop8_inner q r h

end Shor

/-! ## Slab support bounds with their original subspace conditions -/

-- The source excludes range(olHzᵀ) here. This exact premise is retained; the
-- consumer does not replace it by range(olHxᵀ) or certify a standard CSS dX.
example {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hne : v ≠ 0)
    (hker : (olHz (Lx := Lx) (Ly := Ly) (Lz := Lz)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (Matrix.transpose (olHz (Lx := Lx) (Ly := Ly) (Lz := Lz))))) :
    5 ≤ olBitWeight (Lx := Lx) (Ly := Ly) (Lz := Lz) v :=
  QecReproduction.SlabWeightFourGeneralLz.slab_dX_ge_five_general
    hLx hLy hLz hne hker hnot

-- Exact Z-side distance three is restricted to Lx = Ly = 3. It is written
-- as both a universal lower bound and an existential weight-three witness.
example {Lz : Nat} [NeZero Lz] (hLz : 2 ≤ Lz) :
    (∀ v : OLEdge 3 3 Lz → ZMod 2,
      SlabZDistantThree.IsZLogical (Lx := 3) (Ly := 3) (Lz := Lz) v →
      3 ≤ olBitWeight (Lx := 3) (Ly := 3) (Lz := Lz) v) ∧
    (∃ v : OLEdge 3 3 Lz → ZMod 2,
      SlabZDistantThree.IsZLogical (Lx := 3) (Ly := 3) (Lz := Lz) v ∧
      olBitWeight (Lx := 3) (Ly := 3) (Lz := Lz) v = 3) :=
  QecReproduction.SlabZDistantThree.slab_3_3_dZ_eq_three hLz

/-! ## Concrete ancillary fault and its finite residual predicate -/

section AncillaryFault

open QecReproduction.SyndromeExtractionCircuit
open QecReproduction.MeasurementNoiseTolerantCode
open QecReproduction.ThreeQubitCodeCorrection
open QecReproduction.FaultTolerantCircuit
open QecReproduction.SyndromeFaultCounterexample

example : propCircuit (Xat 0 + Xat 3) = Xat 0 :=
  QecReproduction.SyndromeFaultCounterexample.propCircuit_fault

-- The literal input includes data error 0 and the ancillary fault on bit 3.
-- The excluded set {0, (1,1,1)} is the source's finite predicate, not a claim
-- identifying (1,1,1) with the physical repetition-code stabilizer group.
example :
    let input : Fin 5 → Bool := ![true, false, false, true, false]
    let residual : Fin 3 → ZMod 2 :=
      dataErr 1 + dataErr (decode (syndromeBits (extract input)))
    syndromeBits (extract input) ≠ trueSyndrome 1 ∧
      residual ≠ 0 ∧ ¬ (residual = 0 ∨ residual = ![1, 1, 1]) :=
  QecReproduction.SyndromeFaultCounterexample.single_ancilla_fault_breaks_repetition

end AncillaryFault

/-! ## Retained generated certificate summaries

This checks the adopted summary cardinality only; certificate validity and
byte-for-byte synchronization with the JSON data are checked separately.
-/

example : QecReproduction.GeneratedFromCertificates.certificateCount = 25 :=
  QecReproduction.GeneratedFromCertificates.certificateCount_eq

end QuantumInformationStructuresTests.QecReproductionContracts
