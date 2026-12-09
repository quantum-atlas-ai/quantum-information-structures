import Qatlib.Papers.PPTCompose26.Composition.QuantumAlgorithmBridge
import Qatlib.Foundations.PPTMatrix.OperatorCones.Defs
import Qatlib.Papers.PPTCompose26.Composition.ChoiBridge
import Qatlib.Papers.PPTCompose26.Composition.NonTrivial
import Qatlib.Papers.PPTCompose26.Composition.Solution
import Qatlib.Papers.PPTCompose26.Composition.SpecialFamilies
import QuantumInformationStructures.PPTCompositionReconstruction.PPTDecomposition


/-!
# Strict Regression Tests for `PPTCompositionReconstruction`

Verifies:
1. Exact theorem signatures and types for the `2(d-1)` PPT composition bound and all corollaries
   in `Solution.lean`;
2. Bidirectional bridges and native `Qatlib` consumer theorems in
   `QuantumAlgorithmBridge.lean`;
3. Two-sided ideal closure, conic/convex closures, trace-replacement channels, depolarizing
   mixtures, arbitrary-basis pinching maps, Peres–Horodecki criterion, CP chain absorption,
   and all-power threshold theorems in `SpecialFamilies.lean`;
4. Bridge 9 native library consumers in `QuantumAlgorithmBridge.lean`;
5. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`) via `#guard_msgs`.
-/

namespace QuantumInformationStructuresTests.PPTCompositionReconstructionRegression

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.FiniteLocc.LOCCProgram

/-! ## 1. Core Reconstruction Endpoints (`Solution.lean`) -/

theorem regression_compose_ppt_maps_entanglementBreaking (d : ℕ) (hd : 2 ≤ d)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ i)) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) :=
  Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking d hd Φ hΦ

theorem regression_ebIndex_le_of_isPPTMap (d : ℕ) (hd : 2 ≤ d)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap T) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex T ≤ ((2 * (d - 1) : ℕ) : ℕ∞) :=
  Qatlib.Papers.PPTCompose26.Composition.ebIndex_le_of_isPPTMap d hd T hT

theorem regression_compose_at_least_ppt_maps_entanglementBreaking (d : ℕ) (hd : 2 ≤ d) (N : ℕ)
    (hN : 2 * (d - 1) ≤ N) (Φ : Fin N → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ i)) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) :=
  Qatlib.Papers.PPTCompose26.Composition.compose_at_least_ppt_maps_entanglementBreaking d hd N hN Φ hΦ

theorem regression_compose_ppt_map_interleaved_entanglementBreaking (d : ℕ) (hd : 2 ≤ d)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap T)
    (S : Fin (2 * (d - 1) - 1) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (S i)) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (T :: List.ofFn fun i => T ∘ₗ S i)) :=
  Qatlib.Papers.PPTCompose26.Composition.compose_ppt_map_interleaved_entanglementBreaking d hd T hT S hS

theorem regression_boundary_and_choi_checks (d p : ℕ) (hd : 2 ≤ d)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) :
    (¬ Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (LinearMap.id : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (LinearMap.id : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) = ⊤) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (0 : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) ∧
      Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (0 : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) = 1) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin 2)) ∧
      ¬ Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin 2))) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking Φ ↔
      Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin d) Φ
        (Qatlib.Foundations.PPTMatrix.OperatorCones.pureState (fun x : Fin d × Fin d => if x.1 = x.2 then (1 : ℂ) else 0)))) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.id_not_entanglementBreaking d hd,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_id_eq_top d hd,
   Qatlib.Papers.PPTCompose26.Composition.zero_map_isPPTMap_and_ebIndex_eq_one d,
   Qatlib.Papers.PPTCompose26.Composition.transposeMap_isCompletelyCopositive_not_isCompletelyPositive,
   Qatlib.Papers.PPTCompose26.Composition.choi_isEntanglementBreaking_iff Φ⟩

/-! ## 2. Bidirectional Bridges & Native `Qatlib` Consumers -/

theorem regression_bridges {d e : ℕ} (r : ℕ)
    (T : Operator d →ₗ[ℂ] Operator e)
    (X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    ((Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin r) T :
        Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ →
          Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ) = ChannelAmplification T r) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive T ↔ CompletelyPositive T) ∧
    (ChoiMatrix T = Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin d) T (Qatlib.Foundations.PPTMatrix.OperatorCones.pureState (Qatlib.Papers.PPTCompose26.Composition.omegaVec d))) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef X = (PartialTranspose X).transpose) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X ↔ IsSeparableSub X) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking T ↔ IsSeparableSub (ChoiMatrix T)) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.refMap_eq_channelAmplification r T,
   Qatlib.Papers.PPTCompose26.Composition.isCompletelyPositive_iff_completelyPositive T,
   Qatlib.Papers.PPTCompose26.Composition.choiMatrix_eq_refMap_omegaVec T,
   Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_eq_partialTranspose_transpose X,
   Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_isSeparableSub X,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_iff_choi_isSeparableSub T⟩

theorem regression_compose_ppt_maps_entanglementBreaking_lib (d : ℕ) (hd : 2 ≤ d)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ : ∀ i, Qatlib.Papers.PPTCompose26.Composition.IsPPT (Φ i)) :
    IsSeparableSub (ChoiMatrix (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ))) ∧
    ∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) r X) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_choi_isSeparableSub d hd Φ hΦ,
   Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking_lib d hd Φ hΦ⟩

theorem regression_compose_quantumChannels_entanglementBreaking_lib (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (2 * (d - 1)) → QuantumChannel d d)
    (hQ_copos : ∀ i, CompletelyPositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin d) ∘ₗ (Q i).map)) :
    ∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn fun i => (Q i).map)) r X) :=
  Qatlib.Papers.PPTCompose26.Composition.compose_quantumChannels_entanglementBreaking_lib d hd Q hQ_copos

theorem regression_special_families_bridge_consumers
    {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k)
    (σ : Operator d) (hσ : σ.PosSemidef)
    (U V : Operator d)
    {k : ℕ} (K : Fin k → Operator d) (σ_mp : Fin k → Operator d)
    (hσ_mp : ∀ i, (σ_mp i).PosSemidef)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ : ∀ i, Qatlib.Papers.PPTCompose26.Composition.IsPPT (Φ i))
    (Ψ_post Ψ_pre : Module.End ℂ (Operator d))
    (hΨ_post : CompletelyPositive Ψ_post)
    (hΨ_pre : CompletelyPositive Ψ_pre) :
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Papers.PPTCompose26.Composition.diagPinchMap w) r X)) ∧
    IsSeparableSub (ChoiMatrix (Qatlib.Papers.PPTCompose26.Composition.diagPinchMap w)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ) r X)) ∧
    IsSeparableSub (ChoiMatrix (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Papers.PPTCompose26.Composition.basisPinchMap U V w) r X)) ∧
    IsSeparableSub (ChoiMatrix (Qatlib.Papers.PPTCompose26.Composition.basisPinchMap U V w)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp) r X)) ∧
    IsSeparableSub (ChoiMatrix (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification ((Ψ_post ∘ₗ Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) ∘ₗ Ψ_pre) r X)) ∧
    IsSeparableSub (ChoiMatrix ((Ψ_post ∘ₗ Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) ∘ₗ Ψ_pre)) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_entanglementBreaking_lib w hw,
   Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_choi_isSeparableSub_lib w hw,
   Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_entanglementBreaking_lib σ hσ,
   Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_choi_isSeparableSub_lib σ hσ,
   Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_entanglementBreaking_lib U V w hw,
   Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_choi_isSeparableSub_lib U V w hw,
   Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_entanglementBreaking_lib K σ_mp hσ_mp,
   Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_choi_isSeparableSub_lib K σ_mp hσ_mp,
   Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking_lib d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre,
   Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_choi_isSeparableSub d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre⟩

/-! ## 3. Special PPT Families & Two-Sided Ideal Strengthenings (`SpecialFamilies.lean`) -/

theorem regression_special_families {d : ℕ} (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex T = 1 ↔ Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking T) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Papers.PPTCompose26.Composition.diagPinchMap w) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.diagPinchMap w) ∧ Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Papers.PPTCompose26.Composition.diagPinchMap w) = 1) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.ebIndex_eq_one_iff T,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_diagPinchMap w hw,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_diagPinchMap_eq_one w hw⟩

theorem regression_conic_and_convex_closures
    {n p : Type*}
    (Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hCP₁ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive Φ₁) (hCP₂ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive Φ₂)
    (hCC₁ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive Φ₁) (hCC₂ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive Φ₂)
    (hPPT₁ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap Φ₁) (hPPT₂ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap Φ₂)
    (hEB₁ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking Φ₁) (hEB₂ : Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking Φ₂)
    {κ : Type*} (X : Matrix (κ × n) (κ × n) ℂ) (hX : Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X)
    (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (Φ₁ + Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive ((p₁ : ℂ) • Φ₁) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (Φ₁ + Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive ((p₁ : ℂ) • Φ₁) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ₁ + Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap ((p₁ : ℂ) • Φ₁) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable ((p₁ : ℂ) • X) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Φ₁ + Φ₂) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking ((p₁ : ℂ) • Φ₁) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.add hCP₁ hCP₂,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.smul_of_nonneg hCP₁ p₁ hp₁,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.convex_combination hCP₁ hCP₂ p₁ p₂ hp₁ hp₂,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.add hCC₁ hCC₂,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.smul_of_nonneg hCC₁ p₁ hp₁,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.convex_combination hCC₁ hCC₂ p₁ p₂ hp₁ hp₂,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.add hPPT₁ hPPT₂,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.smul_of_nonneg hPPT₁ p₁ hp₁,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.convex_combination hPPT₁ hPPT₂ p₁ p₂ hp₁ hp₂,
   Qatlib.Papers.PPTCompose26.Composition.IsSeparable.smul_of_nonneg hX p₁ hp₁,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.add hEB₁ hEB₂,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.smul_of_nonneg hEB₁ p₁ hp₁,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.convex_combination hEB₁ hEB₂ p₁ p₂ hp₁ hp₂⟩

theorem regression_trace_replace_and_pure_state_families
    {d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef)
    (ψ : Fin d → ℂ) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ) ∧ Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap σ) = 1) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap (Qatlib.Foundations.PPTMatrix.OperatorCones.pureState ψ)) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap (Qatlib.Foundations.PPTMatrix.OperatorCones.pureState ψ)) ∧ Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap (Qatlib.Foundations.PPTMatrix.OperatorCones.pureState ψ)) = 1) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_traceReplaceMap σ hσ,
   Qatlib.Papers.PPTCompose26.Composition.isPPTMap_traceReplaceMap_of_posSemidef σ hσ,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_of_posSemidef_eq_one σ hσ,
   Qatlib.Papers.PPTCompose26.Composition.isPPTMap_traceReplaceMap_pureState ψ,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_pureState_eq_one ψ⟩

theorem regression_depolarizing_and_arbitrary_basis_pinching
    {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hPPT : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap Φ) (hEB : Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking Φ)
    (U V : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.depolarizeMix p Φ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Papers.PPTCompose26.Composition.depolarizeMix p Φ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Papers.PPTCompose26.Composition.basisPinchMap U V w) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Papers.PPTCompose26.Composition.basisPinchMap U V w) = 1 :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isPPTMap_depolarizeMix_one hp0 hp1 hPPT,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_depolarizeMix_one hp0 hp1 hEB,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_basisPinchMap U V w hw,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_basisPinchMap_eq_one U V w hw⟩

theorem regression_section7_finite_sums
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {n p : Type*}
    (Φ : ι → Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hCP : ∀ i ∈ s, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (Φ i))
    (hCC : ∀ i ∈ s, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (Φ i))
    (hPPT : ∀ i ∈ s, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ i))
    (hEB : ∀ i ∈ s, Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Φ i)) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (∑ i ∈ s, Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (∑ i ∈ s, Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (∑ i ∈ s, Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (∑ i ∈ s, Φ i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (∑ i ∈ s, (w i : ℂ) • Φ i) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum s Φ hCP,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum_smul_of_nonneg s w hw Φ hCP,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum s Φ hCC,
   Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum_smul_of_nonneg s w hw Φ hCC,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum s Φ hPPT,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum_smul_of_nonneg s w hw Φ hPPT,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum s Φ hEB,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum_smul_of_nonneg s w hw Φ hEB⟩

theorem regression_section7_measure_prepare_and_transpose_depolarize
    {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσT : σᵀ.PosSemidef)
    {k : ℕ} (K : Fin k → Matrix (Fin d) (Fin d) ℂ) (σ_mp : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hσ_mp : ∀ i, (σ_mp i).PosSemidef) (hσT_mp : ∀ i, (σ_mp i)ᵀ.PosSemidef)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ i))
    (Ψ_post Ψ_pre : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΨ_post : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive Ψ_post)
    (hΨ_pre : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive Ψ_pre) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp) = 1) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap K σ_mp) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin d) ∘ₗ Qatlib.Papers.PPTCompose26.Composition.transposeDepolarizeMix p σ =
      Qatlib.Papers.PPTCompose26.Composition.depolarizeMix p LinearMap.id (σᵀ)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (Qatlib.Papers.PPTCompose26.Composition.transposeDepolarizeMix p σ) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive (Qatlib.Papers.PPTCompose26.Composition.transposeDepolarizeMix p (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking ((Ψ_post ∘ₗ Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) ∘ₗ Ψ_pre) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Ψ_post ∘ₗ Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ) ∘ₗ Ψ_pre) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_measurePrepareMap K σ_mp hσ_mp,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_measurePrepareMap_eq_one K σ_mp hσ_mp,
   Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap K σ_mp hσ_mp hσT_mp,
   Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap_of_posSemidef K σ_mp hσ_mp,
   Qatlib.Papers.PPTCompose26.Composition.transposeMap_comp_transposeDepolarizeMix p σ,
   Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix hp0 hp1 hσT,
   Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix_one hp0 hp1,
   Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre,
   Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking' d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre⟩

theorem regression_section8_schmidt_and_heterogeneous
    {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n]
    {s : ℕ} (X Y : Matrix (κ × n) (κ × n) ℂ)
    (hX : Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s X) (hY : Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s Y)
    (c : ℝ) (hc : 0 ≤ c) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ι : Type*} (s_idx : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s_idx, 0 ≤ w i)
    (Xs : ι → Matrix (κ × n) (κ × n) ℂ) (hXs : ∀ i ∈ s_idx, Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s (Xs i))
    (d j k : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (Φ_j : Fin (2 * j) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hΦ_j : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ_j i))
    (X_kd : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX_kd : X_kd.PosSemidef)
    (Φ_k : Fin (2 * (k - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hΦ_k : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ_k i))
    {s_init : ℕ} (hs_init : s_init ≤ j + 1) (hX_init : Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s_init X_kd)
    (Φ_het : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ_het : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (Φ_het i))
    (S : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (S i))
    (Ψ_post : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hpost : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive Ψ_post) :
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X ↔ Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE 1 X) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s ((c : ℂ) • X) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s ((a : ℂ) • X + (b : ℂ) • Y) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE s (∑ i ∈ s_idx, (w i : ℂ) • Xs i) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE (max (min k d - j) 1) (Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin k) (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_j)) X_kd) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.schmidtNumber (Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin k) (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_j)) X_kd) ≤ max (min k d - j) 1 ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin k) (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_j)) X_kd) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (Qatlib.Foundations.PPTMatrix.OperatorCones.refMap (Fin k) (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_k)) X_kd) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Ψ_post ∘ₗ Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_hasSchmidtNumberLE_one,
   Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.smul_of_nonneg hX c hc,
   Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.convex_combination hX hY a b ha hb,
   Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.sum_smul_of_nonneg s_idx w hw Xs hXs,
   Qatlib.Papers.PPTCompose26.Composition.hasSchmidtNumberLE_refMap_comp_ppt_maps d j k Φ_j hΦ_j X_kd hX_kd,
   Qatlib.Papers.PPTCompose26.Composition.schmidtNumber_refMap_comp_ppt_maps_le d j k Φ_j hΦ_j X_kd hX_kd,
   Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE d j k Φ_j hΦ_j hX_init hs_init,
   Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_ref_le k d hk Φ_k hΦ_k X_kd hX_kd,
   Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking d hd Φ_het hΦ_het S hS,
   Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_post_entanglementBreaking d hd Φ_het hΦ_het S hS Ψ_post hpost⟩

theorem regression_bridge_schmidt_and_heterogeneous
    {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX : X.PosSemidef)
    (Φ_ref : Fin (2 * (k - 1)) → Module.End ℂ (Operator d))
    (hΦ_ref : ∀ i, Qatlib.Papers.PPTCompose26.Composition.IsPPT (Φ_ref i))
    (Φ_het : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ_het : ∀ i, Qatlib.Papers.PPTCompose26.Composition.IsPPT (Φ_het i))
    (S : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hS : ∀ i, CompletelyPositive (S i)) :
    (IsSeparableSub X ↔ Qatlib.Foundations.PPTMatrix.OperatorCones.HasSchmidtNumberLE 1 X) ∧
    IsSeparableSub (ChannelAmplification (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_ref)) k X) ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) r Y)) ∧
    IsSeparableSub (ChoiMatrix (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn fun i => Φ_het i ∘ₗ S i))) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_iff_hasSchmidtNumberLE_one X,
   Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib k d hk Φ_ref hΦ_ref X hX,
   Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib d hd Φ_het hΦ_het S hS,
   Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib d hd Φ_het hΦ_het S hS⟩

theorem regression_section9_peres_horodecki_and_absorption
    {κ n p : Type*} [Fintype κ] [Fintype n] [Finite p]
    (A : Matrix κ κ ℂ) (B : Matrix n n ℂ)
    {ι : Type*} (s : Finset ι) (Xs : ι → Matrix (κ × n) (κ × n) ℂ)
    (X : Matrix (κ × n) (κ × n) ℂ) (hX : Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X)
    (Φ_eb : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) (hΦ_eb : Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking Φ_eb)
    (L : List (Module.End ℂ (Matrix n n ℂ)))
    (hL_cp : ∀ φ ∈ L, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive φ)
    (hL_eb : ∃ ψ ∈ L, Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking ψ)
    {N : ℕ} (Φ_seq : Fin N → Module.End ℂ (Matrix n n ℂ))
    (hseq_cp : ∀ i, Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (Φ_seq i))
    (hseq_eb : ∃ i₀ : Fin N, Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Φ_seq i₀)) :
    (Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef (A ⊗ₖ B) = Aᵀ ⊗ₖ B) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef (∑ i ∈ s, Xs i) = ∑ i ∈ s, Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef (Xs i)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef X) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.partialTransposeRef X).PosSemidef ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyCopositive Φ_eb ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap Φ_eb ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList L) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_seq)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ_seq)) = 1 :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_kronecker A B,
   Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_sum s Xs,
   Qatlib.Papers.PPTCompose26.Composition.IsSeparable.partialTransposeRef hX,
   Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef hX,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isCompletelyCopositive hΦ_eb,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isPPTMap hΦ_eb,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_compList_of_mem L hL_cp hL_eb,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists Φ_seq hseq_cp hseq_eb,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_ofFn_of_exists_eq_one Φ_seq hseq_cp hseq_eb⟩

theorem regression_section9_power_threshold
    {n : Type*} [Finite n]
    (T_cp : Module.End ℂ (Matrix n n ℂ)) (hT_cp : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive T_cp)
    (T_ppt : Module.End ℂ (Matrix n n ℂ)) (hT_ppt : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap T_ppt)
    (m : ℕ) (hm : 1 ≤ m)
    (T_eb : Module.End ℂ (Matrix n n ℂ)) (hT_eb_cp : Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive T_eb)
    {m_eb M_eb : ℕ} (hm_eb : Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (T_eb ^ m_eb)) (hle : m_eb ≤ M_eb)
    (d : ℕ) (hd : 2 ≤ d)
    (T_d : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT_d : Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap T_d)
    (M : ℕ) (hM : 2 * (d - 1) ≤ M) :
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsCompletelyPositive (T_cp ^ m) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsPPTMap (T_ppt ^ m) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (T_eb ^ M_eb) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (T_d ^ M) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.ebIndex (T_d ^ M) = 1 :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.pow hT_cp m,
   Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.pow hT_ppt hm,
   Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.pow_of_le hT_eb_cp hm_eb hle,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le d hd T_d hT_d M hM,
   Qatlib.Papers.PPTCompose26.Composition.ebIndex_pow_of_le_eq_one d hd T_d hT_d M hM⟩

theorem regression_bridge9_consumers
    {k d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX : IsSeparableSub X)
    (T : Operator d →ₗ[ℂ] Operator d)
    (hT_eb : CompletelyPositive T ∧
      ∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
        Y.PosSemidef → IsSeparableSub (ChannelAmplification T r Y))
    {N : ℕ} (Φ : Fin N → Module.End ℂ (Operator d))
    (hΦ_cp : ∀ i, CompletelyPositive (Φ i))
    (hΦ_eb : ∃ i₀ : Fin N, Qatlib.Foundations.PPTMatrix.OperatorCones.IsEntanglementBreaking (Φ i₀))
    (T_ppt : Module.End ℂ (Operator d)) (hT_ppt : Qatlib.Papers.PPTCompose26.Composition.IsPPT T_ppt)
    (M : ℕ) (hM : 2 * (d - 1) ≤ M) :
    (PartialTranspose X).PosSemidef ∧
    Qatlib.Papers.PPTCompose26.Composition.IsPPT T ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (Qatlib.Foundations.PPTMatrix.OperatorCones.compList (List.ofFn Φ)) r Y)) ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (T_ppt ^ M) r Y)) ∧
    IsSeparableSub (ChoiMatrix (T_ppt ^ M)) :=
  ⟨Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_partialTranspose_posSemidef_lib X hX,
   Qatlib.Papers.PPTCompose26.Composition.isPPT_of_isEntanglementBreaking_lib T hT_eb,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists_lib Φ hΦ_cp hΦ_eb,
   Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le_lib d hd T_ppt hT_ppt M hM,
   Qatlib.Papers.PPTCompose26.Composition.choi_pow_isSeparableSub_of_le_lib d hd T_ppt hT_ppt M hM⟩

/-! ## 4. Axiom Hygiene Audit (`#guard_msgs`) -/

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_isSeparableSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_isSeparableSub

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_diagPinchMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_diagPinchMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_of_posSemidef_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_of_posSemidef_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_pureState_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_pureState_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_depolarizeMix_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_depolarizeMix_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_basisPinchMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_basisPinchMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_measurePrepareMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_measurePrepareMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_measurePrepareMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_measurePrepareMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap_of_posSemidef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.transposeMap_comp_transposeDepolarizeMix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.transposeMap_comp_transposeDepolarizeMix

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_hasSchmidtNumberLE_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_hasSchmidtNumberLE_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.convex_combination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.convex_combination

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.hasSchmidtNumberLE_refMap_comp_ppt_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.hasSchmidtNumberLE_refMap_comp_ppt_maps

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.schmidtNumber_refMap_comp_ppt_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.schmidtNumber_refMap_comp_ppt_maps_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_ref_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_ref_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_post_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_post_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_iff_hasSchmidtNumberLE_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_iff_hasSchmidtNumberLE_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_kronecker

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsSeparable.partialTransposeRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsSeparable.partialTransposeRef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isCompletelyCopositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isCompletelyCopositive

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isPPTMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isPPTMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_compList_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_compList_of_mem

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_ofFn_of_exists_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_ofFn_of_exists_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.pow

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.pow

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.pow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.pow_of_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_partialTranspose_posSemidef_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_partialTranspose_posSemidef_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPT_of_isEntanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPT_of_isEntanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.choi_pow_isSeparableSub_of_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.choi_pow_isSeparableSub_of_le_lib

end QuantumInformationStructuresTests.PPTCompositionReconstructionRegression
