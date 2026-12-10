module

public import QuantumInformationStructures.JointControlRobustnessComplexity.Gap
public import QuantumInformationStructures.JointControlRobustnessComplexity.Certificate
public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!

# Interfaces for the two promise-reduction directions in S107.
-/

@[expose] public section

namespace QuantumInformationStructures.JointControlRobustnessComplexity

/-- Analytic parameters of the graph separator. -/
noncomputable def unsafeCut (D k : ℝ) : ℝ := 1 - 6/D + 1/(2*D*k)

/-- Safe cutoff after peeling off the largest simplex mass. -/
noncomputable def safeCut (D a : ℝ) : ℝ := 1 - 6/D + 1/(2*D*a) - 2/(15*D*a^2)

/-- Common threshold for target independence number k and dimension D. -/
noncomputable def graphThreshold (D k : ℝ) : ℝ := (safeCut D (k-1) + unsafeCut D k)/2

/-- Half the difference between the safe and unsafe graph bounds. -/
noncomputable def graphMargin (D k : ℝ) : ℝ := (safeCut D (k-1) - unsafeCut D k)/2

/-- The general graph midpoint construction yields the two exact four-vertex constants. -/
theorem graph_gap_four :
    graphThreshold 36 3 = threshold ∧ graphMargin 36 3 = margin := by
  norm_num [graphThreshold, graphMargin, safeCut, unsafeCut, threshold, margin]

/-- The gap remains inverse-polynomial throughout the subcubic graph family, including k = 2. -/
theorem inverse_cubic_margin (D k n : ℝ) (hD : 0 < D) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hDn : D ≤ 12*n) :
    7/(1440*n^3) ≤ graphMargin D k := by
  let a := k-1
  have ha : 0 < a := by dsimp [a]; linarith
  have hkp : 0 < k := by linarith
  have hn : 0 < n := by linarith
  have hr : (1 : ℝ)/2 ≤ a/k := by
    apply (le_div_iff₀ hkp).2
    dsimp [a]
    linarith
  have he : graphMargin D k = (a/k - 4/15)/(4*D*a^2) := by
    unfold graphMargin safeCut unsafeCut
    change (1 - 6/D + 1/(2*D*a) - 2/(15*D*a^2) - (1 - 6/D + 1/(2*D*k)))/2 = _
    field_simp
    dsimp [a]
    ring
  have hden : 4*D*a^2 ≤ 48*n^3 := by
    have han : a ≤ n := by dsimp [a]; linarith
    calc
      _ ≤ 4*(12*n)*n^2 := by gcongr
      _ = _ := by ring
  rw [he]
  calc
    7/(1440*n^3) = ((1 : ℝ)/2 - 4/15)/(48*n^3) := by ring
    _ ≤ ((1 : ℝ)/2 - 4/15)/(4*D*a^2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ ≤ _ := by gcongr

/-- The two inequalities implied by the graph estimates are oriented SAFE, then UNSAFE. -/
theorem graph_promise_gap {α : Type*} (D k : ℝ) (F : α → ℝ)
    (ball : α → Prop) (large : Prop)
    (hSafe : ¬ large → ∀ x, ball x → safeCut D (k-1) ≤ F x)
    (hUnsafe : large → ∃ x, ball x ∧ F x ≤ unsafeCut D k) :
    (¬ large → ∀ x, ball x → graphThreshold D k + graphMargin D k ≤ F x) ∧
    (large → ∃ x, ball x ∧ F x ≤ graphThreshold D k - graphMargin D k) := by
  have h₁ : graphThreshold D k + graphMargin D k = safeCut D (k-1) := by
    unfold graphThreshold graphMargin
    ring
  have h₂ : graphThreshold D k - graphMargin D k = unsafeCut D k := by
    unfold graphThreshold graphMargin
    ring
  simpa only [h₁, h₂] using And.intro hSafe hUnsafe

/-- SAFE and UNSAFE languages over words. Behaviour outside their union is unspecified. -/
structure Promise where
  yes : List Bool → Prop
  no : List Bool → Prop

/-- Binary input and certificate with one explicit separator symbol. -/
def certificateEncoding (w : List Bool × List Bool) : List (Option Bool) :=
  w.1.map some ++ [none] ++ w.2.map some

/-- An ordinary language recognized by a total polynomial-time machine and bounded witnesses. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime certificateEncoding (fun x => [x]) v) ∧
    ∀ x, L x ↔ ∃ c : List Bool, c.length ≤ p.eval x.length ∧ v (x,c) = true

/-- A promise is in coNP when an NP language separates its no inputs from its yes inputs. -/
def InPromiseCoNP (P : Promise) : Prop :=
  ∃ L, InNP L ∧ (∀ x, P.no x → L x) ∧ (∀ x, P.yes x → ¬ L x)

/-- A polynomial-time reduction on binary words, with both promise directions. -/
def Reduces (P Q : Promise) : Prop :=
  ∃ r : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id r) ∧
    (∀ x, P.yes x → Q.yes (r x)) ∧ (∀ x, P.no x → Q.no (r x))

/-- A bounded certificate verifier separates SAFE from UNSAFE on the entire binary domain. -/
theorem promise_membership (P : Promise) (p : Polynomial ℕ)
    (v : List Bool × List Bool → Bool)
    (hPoly : Nonempty (Turing.TM2ComputableInPolyTime certificateEncoding (fun x => [x]) v))
    (hComplete : ∀ x, P.no x → ∃ c : List Bool, c.length ≤ p.eval x.length ∧ v (x,c) = true)
    (hSound : ∀ x, P.yes x → ∀ c : List Bool, c.length ≤ p.eval x.length → v (x,c) ≠ true) :
    InPromiseCoNP P := by
  let L (x : List Bool) := ∃ c : List Bool, c.length ≤ p.eval x.length ∧ v (x,c) = true
  refine ⟨L, ⟨p, v, hPoly, fun _ => Iff.rfl⟩, hComplete, ?_⟩
  intro x hx hL
  obtain ⟨c, hc, hv⟩ := hL
  exact hSound x hx c hc hv

/-- An ordinary SAT-completeness interface, with polynomial-time witnesses on both truth values. -/
def NPCompleteSource (sat : List Bool → Prop) : Prop :=
  ∀ L, InNP L → ∃ s : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id s) ∧ (∀ x, L x ↔ sat (s x))

/-- Closure of the selected finite-tape machine encoding under polynomial-time composition. -/
def WordPolyComposition : Prop :=
  ∀ f g : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) →
    Nonempty (Turing.TM2ComputableInPolyTime id id g) →
    Nonempty (Turing.TM2ComputableInPolyTime id id (g ∘ f))

/-- An NP reduction to UNSAFE gives Promise-coNP hardness when composed with the
reduction of a source promise's complement language to SAT. -/
theorem promise_hardness (target : Promise) (sat : List Bool → Prop)
    (satComplete : NPCompleteSource sat) (compose : WordPolyComposition)
    (encode : List Bool → List Bool)
    (hEncode : Nonempty (Turing.TM2ComputableInPolyTime id id encode))
    (hSAT : ∀ x, sat x → target.no (encode x))
    (hUNSAT : ∀ x, ¬ sat x → target.yes (encode x)) :
    ∀ source, InPromiseCoNP source → Reduces source target := by
  intro source hsource
  obtain ⟨L, hL, hNo, hYes⟩ := hsource
  obtain ⟨s, hs, hSat⟩ := satComplete L hL
  refine ⟨encode ∘ s, compose s encode hs hEncode, ?_, ?_⟩
  · exact fun x hx => hUNSAT _ (fun h => hYes x hx ((hSat x).2 h))
  · exact fun x hx => hSAT _ ((hSat x).1 (hNo x hx))

/-- The finite-precision trace evaluator accepts a dyadic bad point and rejects every
ball-feasible dyadic point on the SAFE side. -/
theorem dyadic_acceptance {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (A : ℕ → (Fin m → ℤ) → ℝ)
    (r T f γ : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hLip : ∀ x y, normSq x ≤ r^2 → normSq y ≤ r^2 →
      |F y - F x| ≤ T * (∑ i, |y i-x i|))
    (hEval : ∀ b u, normSq (fun i => decode b (u i)) ≤ r^2 →
      |A b u - F (fun i => decode b (u i))| ≤ γ/4) :
    ((∃ x, normSq x ≤ r^2 ∧ F x ≤ f-γ) →
      ∃ (b : ℕ) (u : Fin m → ℤ), T*(m : ℝ)/(2 : ℝ)^b ≤ γ/4 ∧
        normSq (fun i => decode b (u i)) ≤ r^2 ∧
        (∀ i, (u i).natAbs < 2^(b+1)) ∧ A b u ≤ f-γ/2) ∧
    ((∀ x, normSq x ≤ r^2 → f+γ ≤ F x) → ∀ b u,
      normSq (fun i => decode b (u i)) ≤ r^2 → f < A b u) := by
  constructor
  · intro hbad
    obtain ⟨b, u, hb, hu, hw, hF⟩ :=
      dyadic_unsafe_witness F r T f γ hr₀ hr₁ hT hγ hLip hbad
    exact ⟨b, u, hb, hu, hw, (approximate_threshold _ _ _ _ hγ (hEval b u hu)).1 hF⟩
  · intro hsafe b u hu
    exact (approximate_threshold _ _ _ _ hγ (hEval b u hu)).2 (hsafe _ hu)

/-- Fixed polynomial-size signed dyadic certificates suffice at bit length N,
and every ball-feasible certificate on a SAFE input is rejected. -/
theorem bit_bounded_acceptance {m : ℕ} (N K : ℕ) (F : (Fin m → ℝ) → ℝ)
    (A : (Fin m → ℤ) → ℝ) (r Δ f γ : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ (2 : ℝ)^N)
    (hK : K ≤ 2^N) (hm : m ≤ 2^N) (hγ : 1/(2 : ℝ)^N ≤ γ)
    (hLip : ∀ x y, normSq x ≤ r^2 → normSq y ≤ r^2 →
      |F y - F x| ≤ (K : ℝ)*Δ * (∑ i, |y i-x i|))
    (hEval : ∀ u, normSq (fun i => decode (4*N+2) (u i)) ≤ r^2 →
      |A u - F (fun i => decode (4*N+2) (u i))| ≤ γ/4) :
    ((∃ x, normSq x ≤ r^2 ∧ F x ≤ f-γ) →
      ∃ u : Fin m → ℤ, normSq (fun i => decode (4*N+2) (u i)) ≤ r^2 ∧
        (∀ i, (u i).natAbs < 2^(4*N+3)) ∧ A u ≤ f-γ/2) ∧
    ((∀ x, normSq x ≤ r^2 → f+γ ≤ F x) → ∀ u,
      normSq (fun i => decode (4*N+2) (u i)) ≤ r^2 → f < A u) := by
  have hpos : 0 < γ := (by positivity : 0 < 1/(2 : ℝ)^N).trans_le hγ
  constructor
  · intro hbad
    obtain ⟨u, hu, hbits, hF⟩ := dyadic_unsafe_witness_at F r ((K : ℝ)*Δ) f γ hr₀ hr₁
      (by positivity) (4*N+2) (precision_from_input_bits N K m Δ γ hK hm hΔ₀ hΔ hγ)
      hLip hbad
    exact ⟨u, hu, hbits, (approximate_threshold _ _ _ _ hpos (hEval u hu)).1 hF⟩
  · intro hsafe u hu
    exact (approximate_threshold _ _ _ _ hpos (hEval u hu)).2 (hsafe _ hu)

end QuantumInformationStructures.JointControlRobustnessComplexity
