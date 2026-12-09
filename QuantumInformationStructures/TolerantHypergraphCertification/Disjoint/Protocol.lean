module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Divergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert

noncomputable section

structure Joint where
  y : ℝ
  n : ℝ
  r : ℝ

def joint {m : ℕ} : List (Copy m) → Joint
  | [] => ⟨1, 1, 0⟩
  | s :: xs => let j := joint xs
    ⟨s.yes * j.y, s.no * j.n, (s.yes - s.no + s.charge) * j.y + s.yes * j.r⟩

/-- Independent copy records have nonnegative joint masses and common support. -/
theorem joint_support {m : ℕ} (hm : 0 < m) (xs : List (Copy m)) :
    0 ≤ (joint xs).y ∧ 0 ≤ (joint xs).n ∧ ((joint xs).y = 0 ↔ (joint xs).n = 0) := by
  induction xs with
  | nil => norm_num [joint]
  | cons s xs ih =>
    obtain ⟨hy, hn, hs⟩ := s.support hm
    obtain ⟨hy', hn', hs'⟩ := ih
    exact ⟨mul_nonneg hy hy', mul_nonneg hn hn', by simp only [joint, mul_eq_zero, hs, hs']⟩

/-- The additive joint charge bounds the divergence of the product record. -/
theorem joint_bound {m : ℕ} (hm : 0 < m) (xs : List (Copy m)) :
    divTerm (joint xs).y (joint xs).n ≤ (joint xs).r - (joint xs).y + (joint xs).n := by
  induction xs with
  | nil => norm_num [joint, divTerm]
  | cons s xs ih =>
    obtain ⟨hy, _, hs⟩ := s.support hm
    obtain ⟨hy', _, hs'⟩ := joint_support hm xs
    simp only [joint]
    rw [divTerm_mul _ _ _ _ hs hs']
    have h₁ := mul_le_mul_of_nonneg_left (s.divTerm_le hm) hy'
    have h₂ := mul_le_mul_of_nonneg_left ih hy
    nlinarith only [h₁, h₂]

/-- One Pauli projection at any unmeasured wire of any already drawn copy. -/
inductive Interleave {m : ℕ} : List (Copy m) → List (Copy m) → List (Copy m) → Prop
  | first {s l r : Copy m} (h : s.Step l r) (xs : List (Copy m)) :
    Interleave (s :: xs) (l :: xs) (r :: xs)
  | rest (s : Copy m) {xs ls rs : List (Copy m)} (h : Interleave xs ls rs) :
    Interleave (s :: xs) (s :: ls) (s :: rs)

/-- A legal measurement on one drawn copy conserves joint masses and does not increase charge. -/
theorem Interleave.laws {m : ℕ} (hm : 0 < m) {s l r : List (Copy m)}
    (h : Interleave s l r) : (joint l).y + (joint r).y = (joint s).y ∧
    (joint l).n + (joint r).n = (joint s).n ∧ (joint l).r + (joint r).r ≤ (joint s).r := by
  induction h with
  | @first s l r h xs =>
    obtain ⟨hy, hn, hc⟩ := h.laws
    simp only [joint]
    refine ⟨by rw [← add_mul, hy], by rw [← add_mul, hn], ?_⟩
    have hy' := (joint_support hm xs).1
    calc
      _ = ((l.yes + r.yes) - (l.no + r.no) + (l.charge + r.charge)) * (joint xs).y +
          (l.yes + r.yes) * (joint xs).r := by ring
      _ ≤ _ := by rw [hy, hn]; gcongr
  | @rest s xs ls rs _ ih =>
    obtain ⟨hy, hn, hc⟩ := ih
    simp only [joint]
    refine ⟨by rw [← mul_add, hy], by rw [← mul_add, hn], ?_⟩
    have hs := (s.support hm).1
    calc
      _ = (s.yes - s.no + s.charge) * (joint xs).y +
          s.yes * ((joint ls).r + (joint rs).r) := by
        rw [← hy]
        ring
      _ ≤ _ := by gcongr

/-- Adding an unmeasured independent copy costs the per-copy rate times the current YES mass. -/
theorem joint_draw {m : ℕ} (hm : 0 < m) (xs : List (Copy m)) :
    joint (Copy.initial m :: xs) = ⟨(joint xs).y, (joint xs).n, rate m * (joint xs).y + (joint xs).r⟩ := by
  obtain ⟨hy, hn, hc⟩ := Copy.initial_laws hm
  simp [joint, hy, hn, hc]

/-- Finite adaptive experiments. Each coin is independent of the input and conditional
on the observed history. Drawing a new copy is itself an action and incurs its cost there. -/
inductive Protocol (m : ℕ) : List (Copy m) → Type
  | stop {xs : List (Copy m)} (yes : Bool) : Protocol m xs
  | draw {xs : List (Copy m)} (next : Protocol m (Copy.initial m :: xs)) : Protocol m xs
  | measure {xs ls rs : List (Copy m)} (legal : Interleave xs ls rs)
    (plus : Protocol m ls) (minus : Protocol m rs) : Protocol m xs
  | coin {xs : List (Copy m)} (p : ℝ) (nonneg : 0 ≤ p) (le_one : p ≤ 1)
    (left right : Protocol m xs) : Protocol m xs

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

def Protocol.run {m : ℕ} : {xs : List (Copy m)} → Protocol m xs → Decision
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

/-- The sum of two valid decision statistics is valid. -/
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

/-- A nonnegative multiple of a valid decision statistic is valid. -/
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

/-- Combining terminal decisions from two branches does not increase divergence. -/
theorem Decision.div_add {a b : Decision} (ha : a.Valid) (hb : b.Valid) :
    (a.add b).div ≤ a.div + b.div := by
  have h := divTerm_add_le ha.y_nonneg hb.y_nonneg ha.n_nonneg hb.n_nonneg
    ha.support.mpr hb.support.mpr
  have hr := divTerm_add_le ha.ry_nonneg hb.ry_nonneg ha.rn_nonneg hb.rn_nonneg
    ha.rsupport.mpr hb.rsupport.mpr
  simp only [Decision.div, Decision.add]
  linarith

/-- A common rescaling of decision masses rescales their divergence. -/
theorem Decision.div_scale (p : ℝ) (a : Decision) : (a.scale p).div = p * a.div := by
  simp [Decision.scale, Decision.div, divTerm_scale, mul_add]

/-- Each finite protocol produces a valid decision statistic. -/
theorem Protocol.valid {m : ℕ} (hm : 0 < m) {xs : List (Copy m)} (t : Protocol m xs) :
    t.run.Valid := by
  induction t with
  | @stop xs b =>
    obtain ⟨hy, hn, hs⟩ := joint_support hm xs
    cases b
    · exact ⟨le_rfl, le_rfl, hy, hn, le_rfl, Iff.rfl, hs⟩
    · exact ⟨hy, hn, le_rfl, le_rfl, le_rfl, hs, Iff.rfl⟩
  | @draw xs next ih =>
    exact { ih with cost_nonneg := add_nonneg ih.cost_nonneg (joint_support hm xs).1 }
  | measure _ _ _ hl hr => exact hl.add hr
  | coin p hp hp' _ _ hl hr => exact (hl.scale hp).add (hr.scale (sub_nonneg.mpr hp'))

/-- The sums of decision masses recover the incoming joint record masses. -/
theorem Protocol.mass {m : ℕ} (hm : 0 < m) {xs : List (Copy m)} (t : Protocol m xs) :
    t.run.y + t.run.ry = (joint xs).y ∧ t.run.n + t.run.rn = (joint xs).n := by
  induction t with
  | stop b => cases b <;> simp [Protocol.run]
  | draw _ ih => simpa [Protocol.run, joint_draw hm] using ih
  | measure legal _ _ hl hr =>
    obtain ⟨hy, hn, _⟩ := legal.laws hm
    simp only [Protocol.run, Decision.add]
    constructor <;> linarith [hl.1, hl.2, hr.1, hr.2]
  | coin p _ _ _ _ hl hr =>
    simp only [Protocol.run, Decision.add, Decision.scale]
    constructor <;> nlinarith [hl.1, hl.2, hr.1, hr.2,
      congrArg (p * ·) hl.1, congrArg (p * ·) hl.2,
      congrArg ((1 - p) * ·) hr.1, congrArg ((1 - p) * ·) hr.2]

/-- Amortized relative entropy bound for arbitrary interleavings. -/
theorem Protocol.information {m : ℕ} (hm : 0 < m) {xs : List (Copy m)} (t : Protocol m xs) :
    t.run.div ≤ rate m * t.run.cost + (joint xs).r - (joint xs).y + (joint xs).n := by
  induction t with
  | @stop xs b => cases b <;> simpa [Protocol.run, Decision.div] using joint_bound hm xs
  | draw next ih =>
    simp only [joint_draw hm] at ih
    simpa [Protocol.run, Decision.div, mul_add, add_assoc] using ih
  | measure legal l r hl hr =>
    obtain ⟨hy, hn, hc⟩ := legal.laws hm
    calc
      _ ≤ l.run.div + r.run.div := Decision.div_add (l.valid hm) (r.valid hm)
      _ ≤ _ := by simp only [Protocol.run, Decision.add]; linarith
  | coin p hp hp' l r hl hr =>
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
    calc
      _ ≤ (l.run.scale p).div + (r.run.scale (1 - p)).div :=
        Decision.div_add ((l.valid hm).scale hp) ((r.valid hm).scale hq)
      _ ≤ _ := by
        rw [Decision.div_scale, Decision.div_scale]
        simp only [Protocol.run, Decision.add, Decision.scale]
        have h₁ := mul_le_mul_of_nonneg_left hl hp
        have h₂ := mul_le_mul_of_nonneg_left hr hq
        nlinarith only [h₁, h₂]

/-- The squared decision gap is bounded by the rate times expected copy cost. -/
theorem Protocol.gap_bound {m : ℕ} (hm : 0 < m) (t : Protocol m [])
    (hg : t.run.n ≤ t.run.y) : 2 * (t.run.y - t.run.n) ^ 2 ≤ rate m * t.run.cost := by
  have ht := t.valid hm
  have hy : t.run.ry = 1 - t.run.y := by have h := (t.mass hm).1; simp [joint] at h; linarith
  have hn : t.run.rn = 1 - t.run.n := by have h := (t.mass hm).2; simp [joint] at h; linarith
  have hd := divTerm_binary ht.n_nonneg (show t.run.y ≤ 1 by linarith [ht.ry_nonneg])
    hg ht.support.mpr (by
      intro he
      have hz : t.run.ry = 0 := by rw [hy, he, sub_self]
      have hz' := ht.rsupport.mp hz
      linarith)
  calc
    _ ≤ t.run.div := by simpa [Decision.div, hy, hn] using hd
    _ ≤ _ := by simpa [joint] using t.information hm

/-- The per-copy information rate is positive for a nonempty block family. -/
theorem rate_pos {m : ℕ} (hm : 0 < m) : 0 < rate m := by
  unfold rate
  positivity

/-- A one-third decision gap forces the stated lower bound on copy cost. -/
theorem copy_lower_bound_of_gap {m : ℕ} (hm : 0 < m) {a b cost : ℝ}
    (hg : 1 / 3 ≤ a - b) (hi : 2 * (a - b) ^ 2 ≤ rate m * cost) :
    1175 * (m : ℝ) / 16 ≤ cost := by
  have hp := rate_pos hm
  have h : (2 / 9 : ℝ) ≤ rate m * cost := by
    calc
      _ = 2 * (1 / 3 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
      _ ≤ _ := hi
  have he : (1175 * (m : ℝ) / 16) * rate m = 2 / 9 := by
    unfold rate
    field_simp [Nat.cast_ne_zero.mpr hm.ne']
    ring
  exact (mul_le_mul_iff_left₀ hp).mp (by rw [he, mul_comm cost]; exact h)

/-- Two-sided success at least two thirds forces the finite-tree YES expectation bound. -/
theorem finite_copy_lower_bound {m : ℕ} (hm : 0 < m) (t : Protocol m [])
    (yes : 2 / 3 ≤ t.run.y) (no : 2 / 3 ≤ t.run.rn) :
    1175 * (m : ℝ) / 16 ≤ t.run.cost := by
  have hn := (t.mass hm).2
  simp [joint] at hn
  exact copy_lower_bound_of_gap hm (show 1 / 3 ≤ t.run.y - t.run.n by linarith)
    (t.gap_bound hm (by linarith))

/-- Syntactic worst-case number of draws, including any unreachable branches. -/
def Protocol.drawBudget {m : ℕ} : {xs : List (Copy m)} → Protocol m xs → ℕ
  | _, .stop _ => 0
  | _, .draw t => t.drawBudget + 1
  | _, .measure _ l r => max l.drawBudget r.drawBudget
  | _, .coin _ _ _ l r => max l.drawBudget r.drawBudget

/-- The worst branch draw count bounds the expected cost after weighting by incoming YES mass. -/
theorem Protocol.cost_le_budget {m : ℕ} (hm : 0 < m) {xs : List (Copy m)} (t : Protocol m xs) :
    t.run.cost ≤ (joint xs).y * t.drawBudget := by
  induction t with
  | stop b => cases b <;> simp [Protocol.run, Protocol.drawBudget]
  | @draw xs next ih =>
    simp only [joint_draw hm] at ih
    simp only [Protocol.run, Protocol.drawBudget, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add_left ih _
  | @measure xs ls rs h l r hl hr =>
    let B := max l.drawBudget r.drawBudget
    have h₁ := mul_le_mul_of_nonneg_left
      (show (l.drawBudget : ℝ) ≤ B by exact_mod_cast le_max_left l.drawBudget r.drawBudget)
      (joint_support hm ls).1
    have h₂ := mul_le_mul_of_nonneg_left
      (show (r.drawBudget : ℝ) ≤ B by exact_mod_cast le_max_right l.drawBudget r.drawBudget)
      (joint_support hm rs).1
    simp only [Protocol.run, Protocol.drawBudget, Decision.add]
    change _ ≤ (joint xs).y * (B : ℝ)
    rw [← (h.laws hm).1, add_mul]
    exact add_le_add (hl.trans h₁) (hr.trans h₂)
  | @coin xs p hp hq l r hl hr =>
    let B := max l.drawBudget r.drawBudget
    have h₁ := mul_le_mul_of_nonneg_left
      (show (l.drawBudget : ℝ) ≤ B by exact_mod_cast le_max_left l.drawBudget r.drawBudget)
      (joint_support hm xs).1
    have h₂ := mul_le_mul_of_nonneg_left
      (show (r.drawBudget : ℝ) ≤ B by exact_mod_cast le_max_right l.drawBudget r.drawBudget)
      (joint_support hm xs).1
    have h := add_le_add (mul_le_mul_of_nonneg_left (hl.trans h₁) hp)
      (mul_le_mul_of_nonneg_left (hr.trans h₂) (sub_nonneg.mpr hq))
    simp only [Protocol.run, Protocol.drawBudget, Decision.add, Decision.scale]
    change _ ≤ (joint xs).y * (B : ℝ)
    nlinarith only [h]

/-- A successful finite tree has a worst branch at least as costly as the stated lower bound. -/
theorem finite_worst_case_lower_bound {m : ℕ} (hm : 0 < m) (t : Protocol m [])
    (yes : 2 / 3 ≤ t.run.y) (no : 2 / 3 ≤ t.run.rn) :
    ⌈1175 * (m : ℝ) / 16⌉₊ ≤ t.drawBudget := by
  apply Nat.ceil_le.mpr
  exact (finite_copy_lower_bound hm t yes no).trans (by simpa [joint] using t.cost_le_budget hm)

end
end HypergraphCert
