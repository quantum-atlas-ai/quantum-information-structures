module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.QuantumChannelKraus
public import QuantumInformationStructures.Concepts.QecReproduction.DensityMatrixEnsemble
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

/-!
# Composition of finite real Kraus channel maps

This file proves that the finite real Kraus channel map is compatible with the
Kraus-family composition already defined in `QuantumChannelKraus`:

`channelMap (comp A B) ρ = channelMap B (channelMap A ρ)`.

Here `comp A B` uses the order `B_j * A_i`, i.e. channel `A` is applied first
and channel `B` second.  The file also proves that a channel map preserves
symmetry, positive semidefiniteness, and (for a Kraus set) the trace, hence
preserves the `IsDensityLike` class `ρᵀ = ρ ∧ IsPSD ρ ∧ trace ρ = 1`.
The composite of two Kraus sets is again a Kraus set, and the composite channel
map is the two-step map.

`DensityMatrixEnsemble.trace_ensDensity` is used to record the trace of a
channel applied to a finite pure-state ensemble density matrix.

Boundary: everything is finite-dimensional over `ℝ`.  Complete positivity as a
separate matrix-level property, Stinespring/environment dilations, complex
Hilbert spaces, and general CPTP theory are not formalized here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace QecReproduction
namespace ChannelComposition

open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms
open DensityMatrixEnsemble

/-- The channel map is compatible with Kraus composition: applying `A` and
then `B` equals applying `comp A B`. -/
theorem channelMap_comp {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) :
    channelMap (comp A B) ρ = channelMap B (channelMap A ρ) := by
  unfold channelMap comp
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun q => (let p := finProdFinEquiv.symm q; B p.2 * A p.1) * ρ *
      (let p := finProdFinEquiv.symm q; B p.2 * A p.1).transpose)]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

/-- Source contract for `QecReproduction.ChannelComposition.qinner_mulVec_transpose` with the stated hypotheses. -/
lemma qinner_mulVec_transpose {n : Nat}
    (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    qinner x (A.mulVec y) = qinner (A.transpose.mulVec x) y := by
  change x ⬝ᵥ (A.mulVec y) = (A.transpose.mulVec x) ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec]
  rw [Matrix.mulVec_transpose]

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_transpose` with the stated hypotheses. -/
theorem channelMap_transpose {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) (hρ : ρ.transpose = ρ) :
    (channelMap A ρ).transpose = channelMap A ρ := by
  unfold channelMap
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hρ]
  simp [Matrix.mul_assoc]

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_psd` with the stated hypotheses. -/
theorem channelMap_psd {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) (hρ : IsPSD ρ) :
    IsPSD (channelMap A ρ) := by
  intro x
  unfold channelMap
  rw [Matrix.sum_mulVec]
  rw [PovmAxioms.qinner_sum]
  apply Finset.sum_nonneg
  intro i _
  calc
    0 ≤ qinner ((A i).transpose.mulVec x)
        (ρ.mulVec ((A i).transpose.mulVec x)) := hρ _
    _ = qinner x ((A i * ρ * (A i).transpose).mulVec x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (qinner_mulVec_transpose (A i) x
        (ρ.mulVec ((A i).transpose.mulVec x))).symm

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_trace` with the stated hypotheses. -/
theorem channelMap_trace {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    (channelMap A ρ).trace = ρ.trace :=
  trace_channelMap A hA ρ

def IsDensityLike {n : Nat} (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ρ.transpose = ρ ∧ IsPSD ρ ∧ ρ.trace = 1

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_preserves_densityLike` with the stated hypotheses. -/
theorem channelMap_preserves_densityLike {n k : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : IsDensityLike ρ) :
    IsDensityLike (channelMap A ρ) := by
  rcases hρ with ⟨hsym, hpsd, htrace⟩
  exact ⟨channelMap_transpose A ρ hsym,
    channelMap_psd A ρ hpsd,
    by rw [channelMap_trace A hA ρ, htrace]⟩

/-- Source contract for `QecReproduction.ChannelComposition.comp_isKrausSet` with the stated hypotheses. -/
theorem comp_isKrausSet {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B) :
    IsKrausSet (comp A B) :=
  isKrausSet_comp A B hA hB

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_ensDensity_trace` with the stated hypotheses. -/
theorem channelMap_ensDensity_trace {m n r : Nat}
    (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A)
    (w : Fin m → ℝ) (ψ : Fin m → Fin n → ℝ) :
    (channelMap A (ensDensity w ψ)).trace = ∑ k, w k * normSq (ψ k) := by
  rw [channelMap_trace A hA, trace_ensDensity]

/-- Source contract for `QecReproduction.ChannelComposition.channelMap_comp_preserves_densityLike` with the stated hypotheses. -/
theorem channelMap_comp_preserves_densityLike {n k l : Nat}
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin l → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsKrausSet A) (hB : IsKrausSet B)
    {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : IsDensityLike ρ) :
    IsDensityLike (channelMap (comp A B) ρ) := by
  rw [channelMap_comp]
  exact channelMap_preserves_densityLike B hB
    (channelMap_preserves_densityLike A hA hρ)

end ChannelComposition
end QecReproduction
