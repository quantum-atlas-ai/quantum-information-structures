module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalPath
import Mathlib.Tactic.FinCases

/-!

# Legal single-qubit actions on drawn copies
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Matrix
open scoped Kronecker

def copyInitial (m : ℕ) : CopyPath m := Blocks.fill ([], [], []) m

theorem copyInitial_firsts (m : ℕ) : copyFirsts (copyInitial m) = Copy.initial m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Effect.initial, copyFirsts (copyInitial m)) = (Effect.initial, Copy.initial m)
    rw [ih]

theorem copyInitial_weight (m : ℕ) : copyWeight (copyInitial m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change blockWeight ([], [], []) * copyWeight (copyInitial m) = 1
    rw [ih, mul_one]
    norm_num [blockWeight, repeatMass]

def firsts {m : ℕ} (xs : List (CopyPath m)) : List (Copy m) := xs.map copyFirsts

def pathWeight {m : ℕ} : List (CopyPath m) → ℚ
  | [] => 1
  | p :: ps => copyWeight p * pathWeight ps

/-- The order of the independently drawn copies is newest first. -/
noncomputable def pathMass {m : ℕ} (ρ : Density (Config m)) : List (CopyPath m) → ℝ
  | [] => 1
  | p :: ps => copyBranchMass ρ p * pathMass ρ ps

theorem pathMass_hard {m : ℕ} (hm : 0 < m) (side : Bool) (xs : List (CopyPath m)) :
    pathMass (hardDensity hm side) xs = (pathWeight xs : ℝ) *
      (if side then (joint (firsts xs)).y else (joint (firsts xs)).n) := by
  induction xs with
  | nil => cases side <;> simp [pathMass, pathWeight, firsts, joint]
  | cons x xs ih =>
    cases side <;>
      simp [pathMass, pathWeight, firsts, joint, copyBranchMass_hard hm, ih] <;> ring

def multiplier (last : Option Hit) (a : Axis) (b : Bool) : ℚ :=
  last.elim 1 fun h => overlap h.outcome (pauliOutcome a b)

/-- The physical update plus its derived classification for the first-outcome automaton. -/
structure Measurement {α β : Type} (first : α → β) (mass : α → ℚ)
    (Legal : β → β → β → Prop) (x : α) (a : Axis) where
  updated : Bool → α
  last : Option Hit
  first_ok : match last with
    | none => Legal (first x) (first (updated true)) (first (updated false))
    | some _ => ∀ b, first (updated b) = first x
  mass_ok : ∀ b, mass (updated b) = mass x * multiplier last a b

/-- Lift a legal measurement through a fixed tensor factor or an untouched copy. -/
def Measurement.lift {α β γ δ : Type} {f : α → β} {w : α → ℚ}
    {L : β → β → β → Prop} {g : γ → δ} {v : γ → ℚ} {K : δ → δ → δ → Prop}
    {x : α} {a : Axis} (s : Measurement f w L x a)
    (embed : α → γ) (record : β → δ) (factor : ℚ)
    (hf : ∀ p, g (embed p) = record (f p)) (hv : ∀ p, v (embed p) = factor * w p)
    (hl : ∀ {p l r}, L p l r → K (record p) (record l) (record r)) :
    Measurement g v K (embed x) a where
  updated b := embed (s.updated b)
  last := s.last
  first_ok := by
    have h := s.first_ok
    cases hlast : s.last with
    | none =>
      simp only [hlast] at h ⊢
      simpa only [hf] using hl h
    | some prev =>
      simp only [hlast] at h ⊢
      intro b
      simpa only [hf] using congrArg record (h b)
  mass_ok b := by rw [hv, hv, s.mass_ok, mul_assoc]

def updateBlock (p : BlockPath) (i : Fin 3) (h : Hit) : BlockPath :=
  if i.val = 0 then (p.1 ++ [h], p.2)
  else if i.val = 1 then (p.1, p.2.1 ++ [h], p.2.2)
  else (p.1, p.2.1, p.2.2 ++ [h])

def wireAt (p : BlockPath) (i : Fin 3) : WirePath :=
  if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2

/-- A wire measurement acts as the identity on the other two wires of its block. -/
def blockOperator (i : Fin 3) (h : Hit) : QMat BlockBasis :=
  if i.val = 0 then projector h.outcome ⊗ₖ (1 ⊗ₖ 1)
  else if i.val = 1 then 1 ⊗ₖ (projector h.outcome ⊗ₖ 1)
  else 1 ⊗ₖ (1 ⊗ₖ projector h.outcome)

theorem blockKraus_update (p : BlockPath) (i : Fin 3) (h : Hit) :
    blockKraus (updateBlock p i h) = blockOperator i h * blockKraus p := by
  rcases p with ⟨x, y, z⟩
  fin_cases i <;>
    simp [blockKraus, updateBlock, blockOperator, wireKraus_append_hit, ← mul_kronecker_mul]

def BlockLegal (e l r : Effect) : Prop :=
  ∃ (i : Fin 3) (a : Axis), e.get i = .empty ∧ l = e.set i a.plus ∧ r = e.set i a.minus

def blockMeasure (p : BlockPath) (i : Fin 3) (a : Axis) :
    Measurement blockFirsts blockWeight BlockLegal p a where
  updated b := updateBlock p i (a, b)
  last := (wireAt p i).getLast?
  first_ok := by
    rcases p with ⟨x, y, z⟩
    fin_cases i
    · cases x with
      | nil =>
        exact ⟨0, a, rfl, rfl, rfl⟩
      | cons h hs =>
        simp [wireAt, updateBlock, blockFirsts, WirePath.first,
          List.getLast?_eq_some_getLast (List.cons_ne_nil h hs)]
    · cases y with
      | nil =>
        exact ⟨1, a, rfl, rfl, rfl⟩
      | cons h hs =>
        simp [wireAt, updateBlock, blockFirsts, WirePath.first,
          List.getLast?_eq_some_getLast (List.cons_ne_nil h hs)]
    · cases z with
      | nil =>
        exact ⟨2, a, rfl, rfl, rfl⟩
      | cons h hs =>
        simp [wireAt, updateBlock, blockFirsts, WirePath.first,
          List.getLast?_eq_some_getLast (List.cons_ne_nil h hs)]
  mass_ok b := by
    rcases p with ⟨x, y, z⟩
    fin_cases i <;>
      simp [wireAt, updateBlock, blockWeight, repeatMass_append, multiplier, Hit.outcome] <;> ring

/-- A block and a wire in a copy. The empty block tuple has no address. -/
inductive Position : ℕ → Type
  | here {m : ℕ} (i : Fin 3) : Position (m + 1)
  | there {m : ℕ} (i : Position m) : Position (m + 1)

/-- The selected Pauli projector tensored with identities on all other blocks. -/
def copyOperator : {m : ℕ} → Position m → Hit → QMat (Config m)
  | _ + 1, .here i, h => blockOperator i h ⊗ₖ 1
  | _ + 1, .there i, h => 1 ⊗ₖ copyOperator i h

def copyMeasure : {m : ℕ} → (p : CopyPath m) → Position m → (a : Axis) →
    Measurement copyFirsts copyWeight Copy.Step p a
  | _ + 1, (p, ps), .here i, a =>
    (blockMeasure p i a).lift (·, ps) (·, copyFirsts ps) (copyWeight ps)
      (fun _ => rfl) (fun _ => mul_comm ..) (by
        rintro e l r ⟨j, b, h, rfl, rfl⟩
        exact .first e (copyFirsts ps) j b h)
  | _ + 1, (p, ps), .there i, a =>
    (copyMeasure ps i a).lift (p, ·) (blockFirsts p, ·) (blockWeight p)
      (fun _ => rfl) (fun _ => rfl) (fun h => .rest (blockFirsts p) h)

/-- Inserting the next recorded result applies the corresponding physical Kraus operator. -/
theorem copyKraus_update : {m : ℕ} → (p : CopyPath m) → (i : Position m) →
    (a : Axis) → (b : Bool) →
    copyKraus ((copyMeasure p i a).updated b) = copyOperator i (a, b) * copyKraus p
  | m + 1, (p, ps), .here i, a, b => by
    change blockKraus (updateBlock p i (a, b)) ⊗ₖ copyKraus ps =
      (blockOperator i (a, b) ⊗ₖ 1) * (blockKraus p ⊗ₖ copyKraus ps)
    rw [blockKraus_update]
    have h := mul_kronecker_mul (blockOperator i (a, b)) (blockKraus p)
      (1 : QMat (Config m)) (copyKraus ps)
    rw [one_mul] at h
    exact h
  | _ + 1, (p, ps), .there i, a, b => by
    change blockKraus p ⊗ₖ copyKraus ((copyMeasure ps i a).updated b) =
      (1 ⊗ₖ copyOperator i (a, b)) * (blockKraus p ⊗ₖ copyKraus ps)
    rw [copyKraus_update ps i a b]
    have h := mul_kronecker_mul (1 : QMat BlockBasis) (blockKraus p)
      (copyOperator i (a, b)) (copyKraus ps)
    rw [one_mul] at h
    exact h

def listMeasure {m : ℕ} : (xs : List (CopyPath m)) → Fin xs.length → Position m → (a : Axis) →
    Measurement firsts pathWeight Interleave xs a
  | x :: xs, j, i, a =>
    Fin.cases
      ((copyMeasure x i a).lift (· :: xs) (· :: firsts xs) (pathWeight xs)
        (fun _ => rfl) (fun _ => mul_comm ..) (fun h => .first h (firsts xs)))
      (fun k => (listMeasure xs k i a).lift (x :: ·) (copyFirsts x :: ·) (copyWeight x)
        (fun _ => rfl) (fun _ => rfl) (fun h => .rest (copyFirsts x) h)) j

/-- A measurement address resolves to a first projection or to an input-independent repeat coin. -/
noncomputable def Measurement.toAction {m : ℕ} {xs : List (CopyPath m)} {a : Axis}
    (s : Measurement firsts pathWeight Interleave xs a) : Action m (firsts xs) :=
  match h : s.last with
  | none =>
    .measure (ls := firsts (s.updated true)) (rs := firsts (s.updated false))
      (by simpa only [h] using s.first_ok)
  | some v => Action.repeat v.1 a v.2

theorem Measurement.toAction_first {m : ℕ} {xs : List (CopyPath m)} {a : Axis}
    (s : Measurement firsts pathWeight Interleave xs a) (h : s.last = none) :
    s.toAction = .measure (ls := firsts (s.updated true)) (rs := firsts (s.updated false))
      (by simpa only [h] using s.first_ok) := by
  rcases s with ⟨updated, last, first_ok, mass_ok⟩
  change last = none at h
  subst last
  rfl

theorem Measurement.toAction_repeat {m : ℕ} {xs : List (CopyPath m)} {a : Axis}
    (s : Measurement firsts pathWeight Interleave xs a) (u : Hit) (h : s.last = some u) :
    s.toAction = Action.repeat u.1 a u.2 := by
  rcases s with ⟨updated, last, first_ok, mass_ok⟩
  change last = some u at h
  subst last
  rfl

end HypergraphCert.Physical
