module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.DataPotential
public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Adaptive
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147.Connected

open L17 Information

abbrev HubPath := Outcome × Outcome

def hubInitial : HubPath := (.empty, .empty)

def HubPath.get (h : HubPath) (i : Fin 2) : Outcome :=
  if i = 0 then h.1 else h.2

def HubPath.set (h : HubPath) (i : Fin 2) (o : Outcome) : HubPath :=
  if i = 0 then (o, h.2) else (h.1, o)

def pauliOutcome (a : Axis) (plus : Bool) : Outcome :=
  if plus then a.plus else a.minus

/-- Exact squared overlap for a second Pauli read of an already projected wire. -/
def pauliOverlap (a b : Axis) (s t : Bool) : ℚ :=
  let term := fun x =>
    let u := bra (pauliOutcome a s) false x
    gmul (bra (pauliOutcome b t) false x) (u.1, -u.2)
  let z := term false
  let w := term true
  let n : ℤ := (z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2
  (n : ℚ) / (if a = .z then 1 else 2) / (if b = .z then 1 else 2)

/-- Repeating a Pauli read is a deterministic or fair input-independent coin. -/
theorem repeated_pauli (a b : Axis) (s t : Bool) :
    pauliOverlap a b s t = if a = b then (if s = t then 1 else 0) else 1 / 2 := by
  cases a <;> cases b <;> cases s <;> cases t <;> decide +kernel

/-- Both replacement laws are normalized; their clean-syndrome weights
are the fidelity contributions of a single even or odd replacement. -/
theorem parity_replacement_weights :
    (L17.words.map evenWeight).sum = 1 ∧ (L17.words.map oddWeight).sum = 1 ∧
    (∀ s, 0 ≤ evenWeight s) ∧ (∀ s, 0 ≤ oddWeight s) ∧
    evenWeight 0 = 1 / 4 ∧ oddWeight 0 = 0 := by decide +kernel

def hubAmp (h : HubPath) (x y : Bool) : Gauss :=
  [(false, false), (false, true), (true, false)].foldl (fun a (i,j) =>
    let g := gmul (bra h.1 x i) (bra h.2 y j)
    (a.1 + g.1, a.2 + g.2)) (0, 0)

/-- Born mass for xi = (|00>+|01>+|10>)/sqrt(3), including unmeasured wires. -/
def hubRat (h : HubPath) : ℚ :=
  let n := ([(false, false), (false, true), (true, false), (true, true)].map fun (x,y) =>
    if (h.1 == .empty || !x) && (h.2 == .empty || !y) then
      let g := hubAmp h x y
      g.1 ^ 2 + g.2 ^ 2
    else 0).sum
  (n : ℚ) / (3 * (if isXY h.1 then 2 else 1) * (if isXY h.2 then 2 else 1))

/-- The reference hub record has nonnegative rational mass. -/
private theorem hubRat_nonneg (h : HubPath) : 0 ≤ hubRat h := by
  obtain ⟨a, b⟩ := h
  cases a <;> revert b <;> decide +kernel

/-- A legal hub measurement conserves the reference hub mass. -/
private theorem hubRat_split (h : HubPath) (i : Fin 2) (a : Axis)
    (hf : HubPath.get h i = .empty) :
    hubRat (HubPath.set h i a.plus) + hubRat (HubPath.set h i a.minus) = hubRat h := by
  obtain ⟨u, v⟩ := h
  cases u <;> revert v i a hf <;> decide +kernel

/-- The empty hub record has unit mass. -/
private theorem hubRat_initial : hubRat hubInitial = 1 := by decide +kernel

abbrev Path (m : ℕ) := HubPath × Copy m

def initialPath (m : ℕ) : Path m := (hubInitial, Copy.initial m)

/-- A fresh Pauli read on either a hub or a data wire of one copy. -/
inductive PathStep {m : ℕ} : Path m → Path m → Path m → Prop
  | hub (h : HubPath) (s : Copy m) (i : Fin 2) (a : Axis) (hf : HubPath.get h i = .empty) :
      PathStep (h, s) (HubPath.set h i a.plus, s) (HubPath.set h i a.minus, s)
  | data (h : HubPath) {s l r : Copy m} (step : Copy.Step s l r) :
      PathStep (h, s) (h, l) (h, r)

noncomputable section

/-- The common 23/25 branch enters both hypotheses through its Pauli cylinder
masses. Normalization, positivity and marginalization are the only properties
of this common branch used by the information bound. -/
structure CommonLaw (m : ℕ) where
  mass : Path m → ℝ
  nonneg : ∀ p, 0 ≤ mass p
  initial : mass (initialPath m) = 1
  split : ∀ {s l r}, PathStep s l r → mass l + mass r = mass s

def refMass {m : ℕ} (s : Path m) : ℝ := (hubRat s.1 : ℝ) * s.2.stat.p

def replacedMass {m : ℕ} (even : Bool) (s : Path m) : ℝ :=
  (hubRat s.1 : ℝ) * (if even then s.2.stat.y else s.2.stat.n) / m

def mixtureMass {m : ℕ} (q : CommonLaw m) (even : Bool) (s : Path m) : ℝ :=
  23 / 25 * q.mass s + 2 / 75 * refMass s + 4 / 75 * replacedMass even s

def connectedRate (m : ℕ) : ℝ := 128 / (675 * (m : ℝ))

def connectedCharge {m : ℕ} (s : Path m) : ℝ :=
  (hubRat s.1 : ℝ) * s.2.stat.v / (150 * (m : ℝ) ^ 2)

/-- The cast reference hub mass is nonnegative. -/
private theorem hubR_nonneg (h : HubPath) : 0 ≤ (hubRat h : ℝ) := by
  exact_mod_cast hubRat_nonneg h

/-- The product reference mass of a partial path is nonnegative. -/
private theorem ref_nonneg {m : ℕ} (s : Path m) : 0 ≤ refMass s :=
  mul_nonneg (hubR_nonneg _) s.2.valid.p_nonneg

/-- Both parity replacement masses of a partial path are nonnegative. -/
private theorem replaced_nonneg {m : ℕ} (e : Bool) (s : Path m) :
    0 ≤ replacedMass e s := by
  unfold replacedMass
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (hubR_nonneg _)
  cases e
  · exact s.2.valid.n_lower
  · exact s.2.valid.y_lower

/-- The hard mixture contains at least the weighted reference mass. -/
private theorem mixture_domination {m : ℕ} (q : CommonLaw m) (e : Bool) (s : Path m) :
    2 / 75 * refMass s ≤ mixtureMass q e s := by
  have h₀ := q.nonneg s
  have h₁ := replaced_nonneg e s
  unfold mixtureMass
  linarith

/-- The probability difference is exactly the signed single-replacement term. -/
theorem mixture_difference {m : ℕ} (q : CommonLaw m) (s : Path m) :
    mixtureMass q true s - mixtureMass q false s =
      (hubRat s.1 : ℝ) * s.2.stat.d / (75 * m) := by
  simp only [mixtureMass, replacedMass, ite_true, Bool.false_eq_true, ite_false]
  calc
    _ = (4 / 75 : ℝ) * ((hubRat s.1 : ℝ) * (s.2.stat.y - s.2.stat.n) / m) := by ring
    _ = _ := by
      rw [s.2.valid.difference]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The two mixtures have identical support, including paths outside the reference support. -/
theorem common_support {m : ℕ} (q : CommonLaw m) (s : Path m) :
    0 ≤ mixtureMass q true s ∧ 0 ≤ mixtureMass q false s ∧
    (mixtureMass q true s = 0 ↔ mixtureMass q false s = 0) := by
  have h₁ := mixture_domination q true s
  have h₂ := mixture_domination q false s
  have hp := ref_nonneg s
  have heq : refMass s = 0 → mixtureMass q true s = mixtureMass q false s := by
    intro h
    apply sub_eq_zero.mp
    rw [mixture_difference]
    rcases mul_eq_zero.mp h with h | h
    · simp [h]
    · simp [s.2.valid.d_zero h]
  refine ⟨by linarith, by linarith, ?_⟩
  constructor
  · intro h
    rw [← heq (by linarith), h]
  · intro h
    rw [heq (by linarith), h]

/-- The connected copy charge is nonnegative. -/
theorem charge_nonneg {m : ℕ} (s : Path m) : 0 ≤ connectedCharge s := by
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (hubR_nonneg _) s.2.valid.v_nonneg

/-- The charge controls the squared mixture difference at each partial record. -/
theorem charge_bound {m : ℕ} (hm : 0 < m) (q : CommonLaw m) (s : Path m) :
    (mixtureMass q true s - mixtureMass q false s) ^ 2 ≤
      mixtureMass q false s * connectedCharge s := by
  have hdom := mixture_domination q false s
  have hcharge := charge_nonneg s
  rw [mixture_difference]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hdom hcharge)
  unfold refMass connectedCharge
  have hd := s.2.valid.second
  have hp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg (hubRat s.1 : ℝ))
  field_simp [hp]
  nlinarith only [hh]

/-- Every legal path measurement conserves the reference, replacement and common masses. -/
private theorem path_split {m : ℕ} {s l r : Path m} (step : PathStep s l r) :
    refMass l + refMass r = refMass s ∧
    (∀ e, replacedMass e l + replacedMass e r = replacedMass e s) ∧
    connectedCharge l + connectedCharge r ≤ connectedCharge s := by
  cases step with
  | hub h s i a hf =>
    have hh : (hubRat (HubPath.set h i a.plus) : ℝ) +
        (hubRat (HubPath.set h i a.minus) : ℝ) = (hubRat h : ℝ) := by
      exact_mod_cast hubRat_split h i a hf
    simp only [refMass, replacedMass, connectedCharge, ← add_div, ← add_mul, hh, le_refl, and_true]
    simp
  | data h ds =>
    obtain ⟨hp, hy, hn, _, hv⟩ := ds.stat
    simp only [refMass, replacedMass, connectedCharge, ← add_div, ← mul_add, hp]
    refine ⟨trivial, ?_, ?_⟩
    · intro e
      cases e <;> simp [hy, hn]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (hubR_nonneg _))
        (by positivity)

/-- Both input laws start normalized and the initial charge is 128/(675m). -/
theorem mixture_initial {m : ℕ} (hm : 0 < m) (q : CommonLaw m) :
    mixtureMass q true (initialPath m) = 1 ∧
    mixtureMass q false (initialPath m) = 1 ∧
    connectedCharge (initialPath m) = connectedRate m := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hi := q.initial
  change q.mass (hubInitial, Copy.initial m) = 1 at hi
  simp only [mixtureMass, refMass, replacedMass, connectedCharge, connectedRate,
    initialPath, hi, Copy.initial_stat, hubRat_initial, Rat.cast_one, ite_true, Bool.false_eq_true,
    ite_false, one_mul, mul_one, div_self h]
  refine ⟨by norm_num, by norm_num, ?_⟩
  field_simp [h]
  ring

/-- The explicit two-hub parity mixture is an adaptive one-copy experiment
with Pearson charge at most 128/(675 m). -/
def connectedTrial {m : ℕ} (hm : 0 < m) (q : CommonLaw m) : Trial where
  State := Path m
  initial := initialPath m
  Step := PathStep
  yes := mixtureMass q true
  no := mixtureMass q false
  charge := connectedCharge
  rate := connectedRate m
  rate_nonneg := by unfold connectedRate; positivity
  initial_laws := mixture_initial hm q
  support := common_support q
  charge_nonneg := charge_nonneg
  charge_bound := charge_bound hm q
  laws := by
    intro s l r h
    obtain ⟨hp, he, hc⟩ := path_split h
    have hq := q.split h
    refine ⟨?_, ?_, hc⟩ <;> unfold mixtureMass <;> linarith [he true, he false]

/-- Finite adaptive protocols, including cross-copy interleavings, need
at least (75/64)m copies in YES expectation by binary Pinsker. -/
theorem connected_lower_bound {m : ℕ} (hm : 0 < m) (q : CommonLaw m)
    (π : Protocol (connectedTrial hm q) []) (hy : 2 / 3 ≤ π.run.y) (hn : 2 / 3 ≤ π.run.rn) :
    75 * (m : ℝ) / 64 ≤ π.run.cost := by
  have hc := π.success_cost hy hn
  change 2 / 9 ≤ connectedRate m * π.run.cost at hc
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh : 0 < (675 : ℝ) * m := by positivity
  unfold connectedRate at hc
  have hh' := (le_div_iff₀ hh).mp (show 2 / 9 ≤ (128 * π.run.cost) / (675 * (m : ℝ)) by
    rwa [div_mul_eq_mul_div] at hc)
  linarith

end
end HypergraphS147.Connected
