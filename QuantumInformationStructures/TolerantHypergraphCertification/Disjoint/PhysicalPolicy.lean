module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalAction
import Mathlib.Topology.Order.MonotoneConvergence

/-!

# Compiling the physical stopping process
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Filter Topology
open scoped ENNReal

noncomputable section

/-- A controller can stop, draw, select a Pauli measurement on a live address,
or make a private binary random choice. All previous choices and readouts are
recorded. A controller can retain a discarded address in the record and cease
to select it. -/
inductive Command (m : ℕ) (xs : List (CopyPath m)) : Type
  | stop (verdict : Bool)
  | draw
  | measure (j : Fin xs.length) (v : Position m) (a : Axis)
  | coin (p : ℝ) (nonneg : 0 ≤ p) (le_one : p ≤ 1)

abbrev Controller (m : ℕ) := (past : List Bool) → (xs : List (CopyPath m)) → Command m xs

def Command.advance {m : ℕ} {xs : List (CopyPath m)} (a : Command m xs) (b : Bool) :
    List (CopyPath m) :=
  match a with
  | .stop _ | .coin .. => xs
  | .draw => copyInitial m :: xs
  | .measure j v axis => (listMeasure xs j v axis).updated b

def replay {m : ℕ} (p : Controller m) : List Bool → List (CopyPath m)
  | [] => []
  | b :: past => (p past (replay p past)).advance b

def Command.translate {m : ℕ} {xs : List (CopyPath m)} (a : Command m xs) : Action m (firsts xs) :=
  match a with
  | .stop b => .stop b
  | .draw => .draw
  | .coin q h₀ h₁ => .coin q h₀ h₁
  | .measure j v axis => (listMeasure xs j v axis).toAction

/-- The two input states use exactly the same controller, decoder and compiler. -/
def compile {m : ℕ} (p : Controller m) : Policy m := fun xs past => by
  classical
  exact if h : firsts (replay p past) = xs then h ▸ (p past (replay p past)).translate
    else .stop false

@[simp] theorem compile_replay {m : ℕ} (p : Controller m) (past : List Bool) :
    compile p (firsts (replay p past)) past = (p past (replay p past)).translate := by
  simp [compile]

def terminal {m : ℕ} (yes no : Density (Config m)) (xs : List (CopyPath m))
    (b : Bool) : Decision :=
  if b then ⟨pathMass yes xs, pathMass no xs, 0, 0, 0⟩
  else ⟨0, 0, pathMass yes xs, pathMass no xs, 0⟩

def physicalStep {m : ℕ} (yes no : Density (Config m)) (xs : List (CopyPath m))
    (a : Command m xs) (rest : Bool → Decision) : Decision :=
  match a with
  | .stop b => terminal yes no xs b
  | .draw => { rest false with cost := (rest false).cost + pathMass yes xs }
  | .measure .. => (rest true).add (rest false)
  | .coin q _ _ => ((rest true).scale q).add ((rest false).scale (1 - q))

/-- Both accepting/rejecting masses are kept for each hypothesis, and only
actual draws are charged. This evaluator uses traces of the physical branches. -/
def physicalRunFrom {m : ℕ} (yes no : Density (Config m)) (p : Controller m) (fallback : Bool) :
    ℕ → List Bool → Decision
  | 0, past => terminal yes no (replay p past) fallback
  | k + 1, past =>
    let xs := replay p past
    physicalStep yes no xs (p past xs) (fun b => physicalRunFrom yes no p fallback k (b :: past))

def physicalStats {m : ℕ} (hm : 0 < m) (p : Controller m) (fallback : Bool) (k : ℕ) : Decision :=
  physicalRunFrom (hardDensity hm true) (hardDensity hm false) p fallback k []

private theorem scale_add (r : ℝ) (a b : Decision) :
    (a.add b).scale r = (a.scale r).add (b.scale r) := by
  cases a
  cases b
  simp [Decision.scale, Decision.add, mul_add]

private theorem scale_scale (r s : ℝ) (a : Decision) :
    (a.scale r).scale s = a.scale (s * r) := by
  cases a
  simp [Decision.scale, mul_assoc]

private theorem scale_one (a : Decision) : a.scale 1 = a := by
  cases a
  simp [Decision.scale]

private theorem scale_comm (r s : ℝ) (a : Decision) :
    (a.scale r).scale s = (a.scale s).scale r := by
  rw [scale_scale, scale_scale, mul_comm]

private theorem draw_weight {m : ℕ} (xs : List (CopyPath m)) :
    pathWeight (copyInitial m :: xs) = pathWeight xs := by
  simp [pathWeight, copyInitial_weight]

private theorem draw_firsts {m : ℕ} (xs : List (CopyPath m)) :
    firsts (copyInitial m :: xs) = Copy.initial m :: firsts xs := by
  simp [firsts, copyInitial_firsts]

private theorem repeat_mul {a : Axis} (h : Hit) (b : Bool) :
    (multiplier (some h) a b : ℝ) =
      if b then (pauliOverlap h.1 a h.2 true : ℝ) else 1 - (pauliOverlap h.1 a h.2 true : ℝ) := by
  cases b
  · change (overlap h.outcome (pauliOutcome a false) : ℝ) = _
    rw [Hit.outcome, overlap_complement, overlap_eq, Rat.cast_sub, Rat.cast_one]
    rfl
  · simp [multiplier, Hit.outcome, overlap_eq]

private theorem compile_from {m : ℕ} (hm : 0 < m) (p : Controller m) (fallback : Bool)
    (k : ℕ) (past : List Bool) :
    ((compile p).truncate fallback k (firsts (replay p past)) past).run.scale
      (pathWeight (replay p past) : ℝ) =
      physicalRunFrom (hardDensity hm true) (hardDensity hm false) p fallback k past := by
  induction k generalizing past with
  | zero =>
    cases fallback <;> simp [Policy.truncate, Protocol.run, physicalRunFrom, pathMass_hard hm,
      Decision.scale, terminal]
  | succ k ih =>
    let xs := replay p past
    change ((compile p).truncate fallback (k + 1) (firsts xs) past).run.scale
      (pathWeight xs : ℝ) =
      physicalStep (hardDensity hm true) (hardDensity hm false) xs (p past xs)
        (fun b => physicalRunFrom (hardDensity hm true) (hardDensity hm false) p fallback k (b :: past))
    have translated : compile p (firsts xs) past = (p past xs).translate := compile_replay p past
    have next (b : Bool) : replay p (b :: past) = (p past xs).advance b := rfl
    cases h : p past xs with
    | stop b =>
      cases b <;> simp [Policy.truncate, Protocol.run, Decision.scale,
        translated, h, Command.translate, pathMass_hard hm, physicalStep, terminal]
    | draw =>
      have step : replay p (false :: past) = copyInitial m :: xs := by rw [next, h]; rfl
      have hrec := ih (false :: past)
      rw [step, draw_firsts, draw_weight] at hrec
      simp only [Policy.truncate, translated, h, Command.translate, Protocol.run,
        physicalStep, pathMass_hard hm, ite_true, eq_self]
      rw [← hrec]
      cases ((compile p).truncate fallback k (Copy.initial m :: firsts xs) (false :: past)).run
      simp [Decision.scale, mul_add]
    | coin q h₀ h₁ =>
      have step (b : Bool) : replay p (b :: past) = xs := by rw [next, h]; rfl
      have ht := ih (true :: past)
      have hf := ih (false :: past)
      rw [step] at ht hf
      simp only [Policy.truncate, translated, h, Command.translate, Protocol.run, physicalStep]
      rw [← ht, ← hf, scale_add, scale_comm q, scale_comm (1 - q)]
    | measure j v a =>
      let s := listMeasure xs j v a
      have step (b : Bool) : replay p (b :: past) = s.updated b := by rw [next, h]; rfl
      have ht := ih (true :: past)
      have hf := ih (false :: past)
      rw [step] at ht hf
      simp only [Policy.truncate, translated, h, Command.translate, physicalStep]
      rw [← ht, ← hf]
      have hw b := s.mass_ok b
      have hl := s.first_ok
      cases he : s.last with
      | none =>
        simp only [he, multiplier, Option.elim_none, mul_one] at hw
        have ha : (listMeasure xs j v a).toAction =
            .measure (ls := firsts (s.updated true)) (rs := firsts (s.updated false))
              (by simpa only [he] using s.first_ok) := s.toAction_first he
        simp only [ha, Protocol.run, scale_add, hw]
      | some u =>
        simp only [he] at hl hw
        have ha : (listMeasure xs j v a).toAction = Action.repeat u.1 a u.2 :=
          s.toAction_repeat u he
        simp only [ha, Action.repeat, Protocol.run, scale_add, scale_scale,
          hw, Rat.cast_mul, repeat_mul, ite_true, ite_false, eq_self, Bool.false_eq_true,
          mul_comm (pathWeight xs : ℝ)]
        rw [hl true, hl false]

/-- Every finite cut preserves both decision distributions and the physical draw cost. -/
theorem compile_cap_run {m : ℕ} (hm : 0 < m) (p : Controller m) (fallback : Bool) (k : ℕ) :
    ((compile p).cap fallback k).run = physicalStats hm p fallback k := by
  have h := compile_from hm p fallback k []
  rw [replay, pathWeight, Rat.cast_one, scale_one] at h
  exact h

/-- Supremum of the expected draws actually made before the cut. -/
def physicalExpectedCopies {m : ℕ} (hm : 0 < m) (p : Controller m) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (physicalStats hm p false k).cost

theorem compile_expectedCopies {m : ℕ} (hm : 0 < m) (p : Controller m) :
    (compile p).expectedCopies = physicalExpectedCopies hm p := by
  simp only [Policy.expectedCopies, physicalExpectedCopies, compile_cap_run hm]

def _root_.HypergraphCert.Decision.eventMass (d : Decision) (side verdict : Bool) : ℝ :=
  match side, verdict with
  | true, true => d.y
  | false, true => d.n
  | true, false => d.ry
  | false, false => d.rn

/-- Genuine stopping mass: at the cut a still-running branch is assigned
the other verdict, so it contributes zero to this event. -/
def physicalStopAt {m : ℕ} (hm : 0 < m) (p : Controller m) (side verdict : Bool) (k : ℕ) : ℝ :=
  (physicalStats hm p (!verdict) k).eventMass side verdict

def physicalStopsAS {m : ℕ} (hm : 0 < m) (p : Controller m) (side : Bool) : Prop :=
  Tendsto (fun k => physicalStopAt hm p side true k + physicalStopAt hm p side false k) atTop (𝓝 1)

theorem compile_stopsAS {m : ℕ} (hm : 0 < m) (p : Controller m) :
    (compile p).StopsAlmostSurely ↔ ∀ b, physicalStopsAS hm p b := by
  simp only [Policy.StopsAlmostSurely, physicalStopsAS, physicalStopAt, ← compile_cap_run hm]
  constructor
  · rintro ⟨hy, hn⟩ b
    cases b
    · exact hn
    · exact hy
  · intro h
    exact ⟨h true, h false⟩

private theorem valid_event_nonneg (d : Decision) (h : d.Valid) (side b : Bool) :
    0 ≤ d.eventMass side b := by
  cases side <;> cases b
  · exact h.rn_nonneg
  · exact h.n_nonneg
  · exact h.ry_nonneg
  · exact h.y_nonneg

private theorem event_add (a b : Decision) (side verdict : Bool) :
    (a.add b).eventMass side verdict = a.eventMass side verdict + b.eventMass side verdict := by
  cases side <;> cases verdict <;> rfl

private theorem event_scale (a : Decision) (q : ℝ) (side verdict : Bool) :
    (a.scale q).eventMass side verdict = q * a.eventMass side verdict := by
  cases side <;> cases verdict <;> rfl

private theorem truncate_stop_mono {m : ℕ} (hm : 0 < m) (π : Policy m) (side b : Bool)
    (k : ℕ) (xs : List (Copy m)) (past : List Bool) :
    (π.truncate (!b) k xs past).run.eventMass side b ≤
      (π.truncate (!b) (k + 1) xs past).run.eventMass side b := by
  induction k generalizing xs past with
  | zero =>
    have hn := valid_event_nonneg _ ((π.truncate (!b) 1 xs past).valid hm) side b
    cases side <;> cases b <;> exact hn
  | succ k ih =>
    cases h : π xs past with
    | stop c => simp [Policy.truncate, h]
    | draw =>
      have h := ih (Copy.initial m :: xs) (false :: past)
      cases side <;> cases b <;> simpa [Policy.truncate, ‹π xs past = _›, Protocol.run,
        Decision.eventMass] using h
    | measure h' => simp only [Policy.truncate, h, Protocol.run, event_add]; exact add_le_add (ih _ _) (ih _ _)
    | coin q h₀ h₁ =>
      simp only [Policy.truncate, h, Protocol.run, event_add, event_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) h₀)
        (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr h₁))

theorem physicalStop_mono {m : ℕ} (hm : 0 < m) (p : Controller m) (side b : Bool) :
    Monotone (physicalStopAt hm p side b) := by
  apply monotone_nat_of_le_succ
  intro k
  simpa only [physicalStopAt, ← compile_cap_run hm] using
    truncate_stop_mono hm (compile p) side b k [] []

theorem physicalStop_le_one {m : ℕ} (hm : 0 < m) (p : Controller m) (side b : Bool) (k : ℕ) :
    physicalStopAt hm p side b k ≤ 1 := by
  rw [physicalStopAt, ← compile_cap_run hm]
  have hl := ((compile p).cap (!b) k).mass hm
  have hv := ((compile p).cap (!b) k).valid hm
  simp [joint] at hl
  cases side <;> cases b <;> simp only [Decision.eventMass] <;>
    linarith [hv.y_nonneg, hv.n_nonneg, hv.ry_nonneg, hv.rn_nonneg]

/-- Success is the increasing union of genuine correct stopping events. -/
def physicalSuccess {m : ℕ} (hm : 0 < m) (p : Controller m) (side : Bool) : ℝ :=
  ⨆ k, physicalStopAt hm p side side k

theorem physicalSuccess_tendsto {m : ℕ} (hm : 0 < m) (p : Controller m) (side : Bool) :
    Tendsto (physicalStopAt hm p side side) atTop (𝓝 (physicalSuccess hm p side)) :=
  tendsto_atTop_ciSup (physicalStop_mono hm p side side)
    ⟨1, by rintro _ ⟨k, rfl⟩; exact physicalStop_le_one hm p side side k⟩

/-- The Lüders controller on the two explicit density matrices requires linearly
many fresh copies on the YES input. -/
theorem physical_copy_lower_bound {m : ℕ} (hm : 0 < m) (p : Controller m)
    (halt : ∀ b, physicalStopsAS hm p b) (hs : ∀ b, (2 : ℝ) / 3 ≤ physicalSuccess hm p b) :
    ENNReal.ofReal (1175 * (Fintype.card (Vertex m) : ℝ) / 48) ≤ physicalExpectedCopies hm p := by
  have hy := physicalSuccess_tendsto hm p true
  have hn := physicalSuccess_tendsto hm p false
  change Tendsto (fun k => (physicalStats hm p false k).y) atTop _ at hy
  change Tendsto (fun k => (physicalStats hm p true k).rn) atTop _ at hn
  simp only [← compile_cap_run hm] at hy hn
  rw [← compile_expectedCopies hm p]
  exact (tolerant_hypergraph_phase_certification hm (compile p)
    ((compile_stopsAS hm p).mpr halt) hy hn (hs true) (hs false)).2.2.2.2

end
end HypergraphCert.Physical
