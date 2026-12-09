module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147.Information

noncomputable section

/-- A single-copy binary experiment with a potential that is spent by
growing its adaptive transcript. Step records both outcomes of a legal action. -/
structure Trial where
  State : Type
  initial : State
  Step : State → State → State → Prop
  yes : State → ℝ
  no : State → ℝ
  charge : State → ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  initial_laws : yes initial = 1 ∧ no initial = 1 ∧ charge initial = rate
  support : ∀ s, 0 ≤ yes s ∧ 0 ≤ no s ∧ (yes s = 0 ↔ no s = 0)
  charge_nonneg : ∀ s, 0 ≤ charge s
  charge_bound : ∀ s, (yes s - no s) ^ 2 ≤ no s * charge s
  laws : ∀ {s l r}, Step s l r →
    yes l + yes r = yes s ∧ no l + no r = no s ∧ charge l + charge r ≤ charge s

/-- A trial's local divergence is bounded by its quadratic information charge. -/
private theorem Trial.divTerm_le (M : Trial) (s : M.State) :
    divTerm (M.yes s) (M.no s) ≤ M.charge s :=
  let ⟨hy, hn, hs⟩ := M.support s
  divTerm_le_charge hy hn hs (M.charge_nonneg s) (M.charge_bound s)

structure Joint where
  y : ℝ
  n : ℝ
  r : ℝ

def joint {M : Trial} : List (M.State) → Joint
  | [] => ⟨1, 1, 0⟩
  | s :: xs => let j := joint xs
    ⟨(M.yes s) * j.y, (M.no s) * j.n, ((M.yes s) - (M.no s) + (M.charge s)) * j.y + (M.yes s) * j.r⟩

/-- Joint transcript masses are nonnegative and have common support. -/
theorem joint_support {M : Trial} (xs : List (M.State)) :
    0 ≤ (joint xs).y ∧ 0 ≤ (joint xs).n ∧ ((joint xs).y = 0 ↔ (joint xs).n = 0) := by
  induction xs with
  | nil => norm_num [joint]
  | cons s xs ih =>
    obtain ⟨hy, hn, hs⟩ := M.support s
    obtain ⟨hy', hn', hs'⟩ := ih
    exact ⟨mul_nonneg hy hy', mul_nonneg hn hn', by simp only [joint, mul_eq_zero, hs, hs']⟩

/-- The joint transcript has the sum of copy-wise relative-entropy charges. -/
theorem joint_bound {M : Trial} (xs : List (M.State)) :
    divTerm (joint xs).y (joint xs).n ≤ (joint xs).r - (joint xs).y + (joint xs).n := by
  induction xs with
  | nil => norm_num [joint, divTerm]
  | cons s xs ih =>
    obtain ⟨hy, _, hs⟩ := M.support s
    obtain ⟨hy', _, hs'⟩ := joint_support xs
    simp only [joint]
    rw [divTerm_mul _ _ _ _ hs hs']
    have h₁ := mul_le_mul_of_nonneg_left (M.divTerm_le s) hy'
    have h₂ := mul_le_mul_of_nonneg_left ih hy
    nlinarith only [h₁, h₂]

/-- One Pauli projection at any unmeasured wire of any already drawn copy. -/
inductive Interleave {M : Trial} : List (M.State) → List (M.State) → List (M.State) → Prop
  | first {s l r : M.State} (h : M.Step s l r) (xs : List (M.State)) :
    Interleave (s :: xs) (l :: xs) (r :: xs)
  | rest (s : M.State) {xs ls rs : List (M.State)} (h : Interleave xs ls rs) :
    Interleave (s :: xs) (s :: ls) (s :: rs)

/-- One measurement preserves transcript mass and cannot increase the charge. -/
theorem Interleave.laws {M : Trial} {s l r : List (M.State)}
    (h : Interleave s l r) : (joint l).y + (joint r).y = (joint s).y ∧
    (joint l).n + (joint r).n = (joint s).n ∧ (joint l).r + (joint r).r ≤ (joint s).r := by
  induction h with
  | @first s l r h xs =>
    obtain ⟨hy, hn, hc⟩ := M.laws h
    simp only [joint]
    refine ⟨by rw [← add_mul, hy], by rw [← add_mul, hn], ?_⟩
    have hy' := (joint_support xs).1
    calc
      _ = (((M.yes l) + (M.yes r)) - ((M.no l) + (M.no r)) + ((M.charge l) + (M.charge r))) * (joint xs).y +
          ((M.yes l) + (M.yes r)) * (joint xs).r := by ring
      _ ≤ _ := by rw [hy, hn]; gcongr
  | @rest s xs ls rs _ ih =>
    obtain ⟨hy, hn, hc⟩ := ih
    simp only [joint]
    refine ⟨by rw [← mul_add, hy], by rw [← mul_add, hn], ?_⟩
    have hs := (M.support s).1
    calc
      _ = ((M.yes s) - (M.no s) + (M.charge s)) * (joint xs).y +
          (M.yes s) * ((joint ls).r + (joint rs).r) := by
        rw [← hy]
        ring
      _ ≤ _ := by gcongr

/-- Drawing a new copy adds its initial charge times the current YES mass. -/
theorem joint_draw {M : Trial} (xs : List (M.State)) :
    joint (M.initial :: xs) = ⟨(joint xs).y, (joint xs).n, M.rate * (joint xs).y + (joint xs).r⟩ := by
  obtain ⟨hy, hn, hc⟩ := M.initial_laws
  simp [joint, hy, hn, hc]

/-- Finite adaptive experiments. Each coin is independent of the input and conditional
on the observed history. Drawing a new copy is itself an action and incurs its cost there. -/
inductive Protocol (M : Trial) : List (M.State) → Type
  | stop {xs : List (M.State)} (yes : Bool) : Protocol M xs
  | draw {xs : List (M.State)} (next : Protocol M (M.initial :: xs)) : Protocol M xs
  | measure {xs ls rs : List (M.State)} (legal : Interleave xs ls rs)
    (plus : Protocol M ls) (minus : Protocol M rs) : Protocol M xs
  | coin {xs : List (M.State)} (p : ℝ) (nonneg : 0 ≤ p) (le_one : p ≤ 1)
    (left right : Protocol M xs) : Protocol M xs

structure Decision where
  y : ℝ
  n : ℝ
  ry : ℝ
  rn : ℝ
  cost : ℝ

def Decision.add (a b : Decision) : Decision :=
  ⟨a.y + b.y, a.n + b.n, a.ry + b.ry, a.rn + b.rn, a.cost + b.cost⟩

def Decision.scale (p : ℝ) (a : Decision) : Decision :=
  ⟨p * a.y, p * a.n, p * a.ry, p * a.rn, p * a.cost⟩

def Decision.div (a : Decision) : ℝ := divTerm a.y a.n + divTerm a.ry a.rn

def Protocol.run {M : Trial} : {xs : List (M.State)} → Protocol M xs → Decision
  | xs, .stop true => ⟨(joint xs).y, (joint xs).n, 0, 0, 0⟩
  | xs, .stop false => ⟨0, 0, (joint xs).y, (joint xs).n, 0⟩
  | xs, .draw next => let a := next.run
    { a with cost := a.cost + (joint xs).y }
  | _, .measure _ l r => l.run.add r.run
  | _, .coin p _ _ l r => (l.run.scale p).add (r.run.scale (1 - p))

structure Decision.Valid (a : Decision) : Prop where
  y_nonneg : 0 ≤ a.y
  n_nonneg : 0 ≤ a.n
  ry_nonneg : 0 ≤ a.ry
  rn_nonneg : 0 ≤ a.rn
  cost_nonneg : 0 ≤ a.cost
  support : a.y = 0 ↔ a.n = 0
  rsupport : a.ry = 0 ↔ a.rn = 0

/-- The sum of valid decision outcomes is valid. -/
theorem Decision.Valid.add {a b : Decision} (ha : a.Valid) (hb : b.Valid) : (a.add b).Valid := by
  constructor
  · exact add_nonneg ha.y_nonneg hb.y_nonneg
  · exact add_nonneg ha.n_nonneg hb.n_nonneg
  · exact add_nonneg ha.ry_nonneg hb.ry_nonneg
  · exact add_nonneg ha.rn_nonneg hb.rn_nonneg
  · exact add_nonneg ha.cost_nonneg hb.cost_nonneg
  · simp only [Decision.add, add_eq_zero_iff_of_nonneg ha.y_nonneg hb.y_nonneg,
      add_eq_zero_iff_of_nonneg ha.n_nonneg hb.n_nonneg, ha.support, hb.support]
  · simp only [Decision.add, add_eq_zero_iff_of_nonneg ha.ry_nonneg hb.ry_nonneg,
      add_eq_zero_iff_of_nonneg ha.rn_nonneg hb.rn_nonneg, ha.rsupport, hb.rsupport]

/-- Input-independent randomization preserves validity. -/
theorem Decision.Valid.scale {a : Decision} (ha : a.Valid) {p : ℝ} (hp : 0 ≤ p) :
    (a.scale p).Valid := by
  constructor
  · exact mul_nonneg hp ha.y_nonneg
  · exact mul_nonneg hp ha.n_nonneg
  · exact mul_nonneg hp ha.ry_nonneg
  · exact mul_nonneg hp ha.rn_nonneg
  · exact mul_nonneg hp ha.cost_nonneg
  · simp only [Decision.scale, mul_eq_zero, ha.support]
  · simp only [Decision.scale, mul_eq_zero, ha.rsupport]

/-- Forgetting a binary branch cannot increase decision relative entropy. -/
theorem Decision.div_add {a b : Decision} (ha : a.Valid) (hb : b.Valid) :
    (a.add b).div ≤ a.div + b.div := by
  have h := divTerm_add_le ha.y_nonneg hb.y_nonneg ha.n_nonneg hb.n_nonneg
    ha.support.mpr hb.support.mpr
  have hr := divTerm_add_le ha.ry_nonneg hb.ry_nonneg ha.rn_nonneg hb.rn_nonneg
    ha.rsupport.mpr hb.rsupport.mpr
  simp only [Decision.div, Decision.add]
  linarith

/-- Input-independent randomization scales relative entropy. -/
theorem Decision.div_scale (p : ℝ) (a : Decision) : (a.scale p).div = p * a.div := by
  simp [Decision.scale, Decision.div, divTerm_scale, mul_add]

/-- All decision masses computed from an adaptive experiment are valid. -/
theorem Protocol.valid {M : Trial} {xs : List (M.State)} (t : Protocol M xs) :
    t.run.Valid := by
  induction t with
  | @stop xs b =>
    obtain ⟨hy, hn, hs⟩ := joint_support xs
    cases b
    · exact ⟨le_rfl, le_rfl, hy, hn, le_rfl, Iff.rfl, hs⟩
    · exact ⟨hy, hn, le_rfl, le_rfl, le_rfl, hs, Iff.rfl⟩
  | @draw xs next ih =>
    exact { ih with cost_nonneg := add_nonneg ih.cost_nonneg (joint_support xs).1 }
  | measure _ _ _ hl hr => exact hl.add hr
  | coin p hp hp' _ _ hl hr => exact (hl.scale hp).add (hr.scale (sub_nonneg.mpr hp'))

/-- A finite experiment partitions all transcript mass into two decisions. -/
theorem Protocol.mass {M : Trial} {xs : List (M.State)} (t : Protocol M xs) :
    t.run.y + t.run.ry = (joint xs).y ∧ t.run.n + t.run.rn = (joint xs).n := by
  induction t with
  | stop b => cases b <;> simp [Protocol.run]
  | draw _ ih => simpa [Protocol.run, joint_draw] using ih
  | measure legal _ _ hl hr =>
    obtain ⟨hy, hn, _⟩ := legal.laws
    simp only [Protocol.run, Decision.add]
    constructor <;> linarith [hl.1, hl.2, hr.1, hr.2]
  | coin p _ _ _ _ hl hr =>
    simp only [Protocol.run, Decision.add, Decision.scale]
    constructor <;> nlinarith [hl.1, hl.2, hr.1, hr.2,
      congrArg (p * ·) hl.1, congrArg (p * ·) hl.2,
      congrArg ((1 - p) * ·) hr.1, congrArg ((1 - p) * ·) hr.2]

/-- Amortized relative entropy bound for arbitrary interleavings. -/
theorem Protocol.information {M : Trial} {xs : List (M.State)} (t : Protocol M xs) :
    t.run.div ≤ M.rate * t.run.cost + (joint xs).r - (joint xs).y + (joint xs).n := by
  induction t with
  | @stop xs b => cases b <;> simpa [Protocol.run, Decision.div] using joint_bound xs
  | draw next ih =>
    simp only [joint_draw] at ih
    simpa [Protocol.run, Decision.div, mul_add, add_assoc] using ih
  | measure legal l r hl hr =>
    obtain ⟨hy, hn, hc⟩ := legal.laws
    calc
      _ ≤ l.run.div + r.run.div := Decision.div_add (l.valid) (r.valid)
      _ ≤ _ := by simp only [Protocol.run, Decision.add]; linarith
  | coin p hp hp' l r hl hr =>
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
    calc
      _ ≤ (l.run.scale p).div + (r.run.scale (1 - p)).div :=
        Decision.div_add ((l.valid).scale hp) ((r.valid).scale hq)
      _ ≤ _ := by
        rw [Decision.div_scale, Decision.div_scale]
        simp only [Protocol.run, Decision.add, Decision.scale]
        have h₁ := mul_le_mul_of_nonneg_left hl hp
        have h₂ := mul_le_mul_of_nonneg_left hr hq
        nlinarith only [h₁, h₂]

/-- Success forces an acceptance gap whose square is charged to the draw count. -/
theorem Protocol.gap_bound {M : Trial} (t : Protocol M [])
    (hg : t.run.n ≤ t.run.y) : 2 * (t.run.y - t.run.n) ^ 2 ≤ M.rate * t.run.cost := by
  have ht := t.valid
  have hy : t.run.ry = 1 - t.run.y := by have h := (t.mass).1; simp [joint] at h; linarith
  have hn : t.run.rn = 1 - t.run.n := by have h := (t.mass).2; simp [joint] at h; linarith
  have hd := divTerm_binary ht.n_nonneg (show t.run.y ≤ 1 by linarith [ht.ry_nonneg])
    hg ht.support.mpr (by
      intro he
      have hz : t.run.ry = 0 := by rw [hy, he, sub_self]
      have hz' := ht.rsupport.mp hz
      linarith)
  calc
    _ ≤ t.run.div := by simpa [Decision.div, hy, hn] using hd
    _ ≤ _ := by simpa [joint] using t.information

/-- Correctness on both promises requires at least 2/9 total charge. -/
theorem Protocol.success_cost {M : Trial} (t : Protocol M [])
    (hy : 2 / 3 ≤ t.run.y) (hn : 2 / 3 ≤ t.run.rn) : 2 / 9 ≤ M.rate * t.run.cost := by
  have hmass := t.mass.2
  simp [joint] at hmass
  have hgap : 1 / 3 ≤ t.run.y - t.run.n := by linarith
  calc
    _ = 2 * (1 / 3 : ℝ) ^ 2 := by norm_num
    _ ≤ 2 * (t.run.y - t.run.n) ^ 2 := by gcongr
    _ ≤ _ := t.gap_bound (by linarith)

end
end HypergraphS147.Information
