module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalPolicy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!

# A common controller for a measurable private random seed
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open MeasureTheory
open scoped ENNReal

noncomputable section

abbrev SeedEvent (Ω : Type) [MeasurableSpace Ω] := {s : Set Ω // MeasurableSet s}

/-- An arbitrary measurable yes/no question about the private seed is a
classical operation. Executing several questions implements a finite choice. -/
inductive SeedCommand (Ω : Type) [MeasurableSpace Ω] (m : ℕ) (xs : List (CopyPath m)) : Type
  | stop (verdict : Bool)
  | draw
  | measure (j : Fin xs.length) (v : Position m) (a : Axis)
  | test (s : SeedEvent Ω)

def restrictSeed {Ω : Type} [MeasurableSpace Ω]
    (c s : SeedEvent Ω) (answer : Bool) : SeedEvent Ω :=
  if answer then ⟨c.val ∩ s.val, c.property.inter s.property⟩
  else ⟨c.val \ s.val, c.property.diff s.property⟩

private theorem restrictSeed_subset {Ω : Type} [MeasurableSpace Ω]
    (c s : SeedEvent Ω) (b : Bool) : (restrictSeed c s b).val ⊆ c.val := by
  cases b
  · exact Set.sdiff_subset
  · exact Set.inter_subset_left

def seedRatio {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (c s : SeedEvent Ω) : ℝ :=
  (μ : Measure Ω).real (restrictSeed c s true).val / (μ : Measure Ω).real c.val

theorem seedRatio_nonneg {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (c s : SeedEvent Ω) : 0 ≤ seedRatio μ c s :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem seedRatio_le_one {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (c s : SeedEvent Ω) : seedRatio μ c s ≤ 1 := by
  have h := measureReal_mono (μ := (μ : Measure Ω)) (restrictSeed_subset c s true)
  rcases (measureReal_nonneg (μ := (μ : Measure Ω)) (s := c.val)).eq_or_lt with h₀ | h₀
  · simp [seedRatio, ← h₀]
  · exact (div_le_iff₀ h₀).2 (by simpa using h)

theorem seed_mass_split {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (c s : SeedEvent Ω) (b : Bool) :
    (μ : Measure Ω).real c.val * (if b then seedRatio μ c s else 1 - seedRatio μ c s) =
      (μ : Measure Ω).real (restrictSeed c s b).val := by
  by_cases hz : (μ : Measure Ω).real c.val = 0
  · rw [hz, zero_mul]
    exact (measureReal_mono_null (restrictSeed_subset c s b) hz).symm
  · have h := measureReal_sdiff_add_inter (μ := (μ : Measure Ω)) (s := c.val) s.property
    have hc : (μ : Measure Ω).real c.val * seedRatio μ c s =
        (μ : Measure Ω).real (c.val ∩ s.val) := by
      change (μ : Measure Ω).real c.val *
        ((μ : Measure Ω).real (c.val ∩ s.val) / (μ : Measure Ω).real c.val) = _
      field_simp
    cases b
    · change (μ : Measure Ω).real c.val * (1 - seedRatio μ c s) =
        (μ : Measure Ω).real (c.val \ s.val)
      rw [mul_sub, mul_one, hc]
      linarith only [h]
    · exact hc

structure SeededController (Ω : Type) [MeasurableSpace Ω] (m : ℕ) where
  law : ProbabilityMeasure Ω
  next : List Bool → (xs : List (CopyPath m)) → SeedCommand Ω m xs

def SeedCommand.advance {Ω : Type} [MeasurableSpace Ω] {m : ℕ} {xs : List (CopyPath m)}
    (a : SeedCommand Ω m xs) (b : Bool) : List (CopyPath m) :=
  match a with
  | .stop _ | .test _ => xs
  | .draw => copyInitial m :: xs
  | .measure j v a => (listMeasure xs j v a).updated b

def SeedCommand.compatible {Ω : Type} [MeasurableSpace Ω] {m : ℕ} {xs : List (CopyPath m)}
    (a : SeedCommand Ω m xs) (c : SeedEvent Ω) (b : Bool) : SeedEvent Ω :=
  match a with
  | .test s => restrictSeed c s b
  | _ => c

def SeededController.history {Ω : Type} [MeasurableSpace Ω] {m : ℕ} (p : SeededController Ω m) :
    List Bool → List (CopyPath m) × SeedEvent Ω
  | [] => ([], ⟨Set.univ, MeasurableSet.univ⟩)
  | b :: past =>
    let r := p.history past
    let a := p.next past r.1
    (a.advance b, a.compatible r.2 b)

def SeededController.controller {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    (p : SeededController Ω m) : Controller m := fun past xs =>
  match p.next past xs with
  | .stop b => .stop b
  | .draw => .draw
  | .measure j v a => .measure j v a
  | .test s =>
    let c := (p.history past).2
    .coin (seedRatio p.law c s) (seedRatio_nonneg p.law c s) (seedRatio_le_one p.law c s)

theorem SeededController.replay_eq {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    (p : SeededController Ω m) (past : List Bool) :
    replay p.controller past = (p.history past).1 := by
  induction past with
  | nil => rfl
  | cons b past ih =>
    simp only [replay, SeededController.history]
    rw [ih]
    unfold SeededController.controller
    cases p.next past (p.history past).1 <;> rfl

/-- Product of the conditional private-coin factors along a reproducible prefix. -/
def SeededController.coinProduct {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    (p : SeededController Ω m) : List Bool → ℝ
  | [] => 1
  | b :: past =>
    let r := p.history past
    p.coinProduct past * match p.next past r.1 with
      | .test s => if b then seedRatio p.law r.2 s else 1 - seedRatio p.law r.2 s
      | _ => 1

/-- The chained factors recover the measure of compatible seeds, including zero-mass histories. -/
theorem SeededController.coinProduct_eq {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    (p : SeededController Ω m) (past : List Bool) :
    p.coinProduct past = (p.law : Measure Ω).real (p.history past).2.val := by
  induction past with
  | nil => simp [SeededController.coinProduct, SeededController.history, Measure.real]
  | cons b past ih =>
    simp only [SeededController.coinProduct, SeededController.history, ih]
    cases p.next past (p.history past).1 with
    | test s => exact seed_mass_split p.law (p.history past).2 s b
    | stop _ => exact mul_one _
    | draw => exact mul_one _
    | measure _ _ _ => exact mul_one _

/-- Marginalizing the private seed preserves every physical prefix mass for each input matrix. -/
theorem SeededController.branch_mass {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    (p : SeededController Ω m) (ρ : Density (Config m)) (past : List Bool) :
    p.coinProduct past * pathMass ρ (replay p.controller past) =
      (p.law : Measure Ω).real (p.history past).2.val * pathMass ρ (p.history past).1 := by
  rw [p.coinProduct_eq, p.replay_eq]

end
end HypergraphCert.Physical
