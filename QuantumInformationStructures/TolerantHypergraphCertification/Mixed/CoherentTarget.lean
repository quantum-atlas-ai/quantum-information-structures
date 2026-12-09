module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.ConnectedBound
public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Connected
public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Stopping
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Coherent hard instances on a connected two-hub hypergraph
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147.Connected

open L17 Information
open Filter Topology
open scoped ENNReal

def gadd (a b : Gauss) : Gauss := (a.1 + b.1, a.2 + b.2)
def gstar (a : Gauss) : Gauss := (a.1, -a.2)

def hubCrossNum (h : HubPath) (left : Bool) (x y : Bool) : Gauss :=
  if left then hubAmp h x y else gmul (bra h.1 x true) (bra h.2 y true)

/-- Entry of a partial Pauli effect between the two unnormalized hub kets. -/
def hubGram (h : HubPath) (left right : Bool) : ℚ × ℚ :=
  let g := ([(false, false), (false, true), (true, false), (true, true)].map fun (x,y) =>
    if (h.1 == .empty || !x) && (h.2 == .empty || !y) then
      gmul (gstar (hubCrossNum h left x y)) (hubCrossNum h right x y)
    else (0, 0)).foldl gadd (0, 0)
  let d : ℚ := (if isXY h.1 then 2 else 1) * (if isXY h.2 then 2 else 1)
  ((g.1 : ℚ) / d, (g.2 : ℚ) / d)

/-- Entry between CCZ and port-flipped CCZ after a partial product effect. -/
def blockCross (e : Effect) : ℚ × ℚ :=
  let g := (L17.words.map fun z =>
    if L17.wires.all (fun i => e.get i == .empty || !L17.bit z i) then
      gmul (gstar (amplitude e 0 z)) (amplitude e 1 z)
    else (0, 0)).foldl gadd (0, 0)
  let d : ℚ := (2 : ℚ) ^ (3 + (L17.wires.filter fun i => isXY (e.get i)).length)
  ((g.1 : ℚ) / d, (g.2 : ℚ) / d)

/-- A two-branch Hermitian matrix of partial Born effects. -/
structure Gram (K : Type) where
  p : K
  q : K
  re : K
  im : K
  deriving DecidableEq

def hubProfile (h : HubPath) : Gram ℚ :=
  ⟨(hubGram h true true).1, (hubGram h false false).1,
    (hubGram h true false).1, (hubGram h true false).2⟩

def blockProfile (e : Effect) : Gram ℚ :=
  ⟨bornRat e 0, bornRat e 1, (blockCross e).1, (blockCross e).2⟩

structure Gram.Valid (g : Gram ℝ) : Prop where
  p_nonneg : 0 ≤ g.p
  q_nonneg : 0 ≤ g.q
  cs : g.re ^ 2 + g.im ^ 2 ≤ g.p * g.q

def Gram.Sum {K : Type} [Add K] (s l r : Gram K) : Prop :=
  l.p + r.p = s.p ∧ l.q + r.q = s.q ∧ l.re + r.re = s.re ∧ l.im + r.im = s.im

/-- Each hub Gram profile has nonnegative diagonal and satisfies the determinant inequality. -/
private theorem hub_valid (h : HubPath) :
    0 ≤ (hubProfile h).p ∧ 0 ≤ (hubProfile h).q ∧
    (hubProfile h).re ^ 2 + (hubProfile h).im ^ 2 ≤ (hubProfile h).p * (hubProfile h).q := by
  obtain ⟨a, b⟩ := h
  cases a <;> revert b <;> decide +kernel

/-- The hub Gram profile splits additively under a legal first hub measurement. -/
private theorem hub_split (h : HubPath) (i : Fin 2) (a : Axis)
    (hf : HubPath.get h i = .empty) :
    Gram.Sum (hubProfile h) (hubProfile (HubPath.set h i a.plus))
      (hubProfile (HubPath.set h i a.minus)) := by
  unfold Gram.Sum
  obtain ⟨u, v⟩ := h
  cases u <;> revert v i a hf <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Each data-block Gram profile has nonnegative diagonal and satisfies the determinant inequality. -/
private theorem block_valid (e : Effect) :
    0 ≤ (blockProfile e).p ∧ 0 ≤ (blockProfile e).q ∧
    (blockProfile e).re ^ 2 + (blockProfile e).im ^ 2 ≤ (blockProfile e).p * (blockProfile e).q := by
  obtain ⟨a, b, c⟩ := e
  cases a <;> cases b <;> revert c <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- A legal first block measurement conserves the full block Gram profile. -/
private theorem block_split_profile (e : Effect) (i : Fin 3) (a : Axis)
    (hf : e.get i = .empty) :
    Gram.Sum (blockProfile e) (blockProfile (e.set i a.plus)) (blockProfile (e.set i a.minus)) := by
  unfold Gram.Sum
  obtain ⟨u, v, w⟩ := e
  cases u <;> cases v <;> revert w i a hf <;> decide +kernel

noncomputable section

def Gram.real (g : Gram ℚ) : Gram ℝ := ⟨g.p, g.q, g.re, g.im⟩

def Gram.join (a b : Gram ℝ) : Gram ℝ :=
  ⟨a.p * b.p, a.q * b.q, a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- The entrywise product of two valid Gram profiles is valid. -/
private theorem Gram.Valid.join {a b : Gram ℝ} (ha : a.Valid) (hb : b.Valid) :
    (a.join b).Valid := by
  refine ⟨mul_nonneg ha.p_nonneg hb.p_nonneg, mul_nonneg ha.q_nonneg hb.q_nonneg, ?_⟩
  have h := mul_le_mul ha.cs hb.cs (by positivity) (mul_nonneg ha.p_nonneg ha.q_nonneg)
  dsimp [Gram.join]
  nlinarith only [h]

/-- Casting rational Gram entries to real numbers preserves their split equality. -/
private theorem Gram.Sum.real {s l r : Gram ℚ} (h : Gram.Sum s l r) :
    Gram.Sum s.real l.real r.real := by
  obtain ⟨hp, hq, hr, hi⟩ := h
  dsimp [Gram.Sum, Gram.real]
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hq, by exact_mod_cast hr, by exact_mod_cast hi⟩

/-- The rational determinant and sign constraints give a valid real Gram profile. -/
private theorem Gram.real_valid {g : Gram ℚ} (hp : 0 ≤ g.p) (hq : 0 ≤ g.q)
    (hc : g.re ^ 2 + g.im ^ 2 ≤ g.p * g.q) : g.real.Valid := by
  refine ⟨Rat.cast_nonneg.mpr hp, Rat.cast_nonneg.mpr hq, ?_⟩
  change (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 ≤ (g.p : ℝ) * (g.q : ℝ)
  simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_mul] using
    (Rat.cast_le.mpr hc :
      ((g.re ^ 2 + g.im ^ 2 : ℚ) : ℝ) ≤ ((g.p * g.q : ℚ) : ℝ))

/-- Adjoining a fixed right profile preserves the left Gram split. -/
private theorem Gram.Sum.joinLeft {s l r : Gram ℝ} (h : Gram.Sum s l r) (u : Gram ℝ) :
    Gram.Sum (s.join u) (l.join u) (r.join u) := by
  obtain ⟨hp, hq, hr, hi⟩ := h
  constructor
  · dsimp [Gram.join]; rw [← add_mul, hp]
  constructor
  · dsimp [Gram.join]; rw [← add_mul, hq]
  constructor <;> dsimp [Gram.join] <;> linarith [congrArg (· * u.re) hr,
    congrArg (· * u.im) hi, congrArg (· * u.im) hr, congrArg (· * u.re) hi]

/-- The entrywise Gram product is commutative. -/
private theorem Gram.join_comm (a b : Gram ℝ) : a.join b = b.join a := by
  unfold Gram.join
  congr 1 <;> ring

/-- Adjoining a fixed left profile preserves the right Gram split. -/
private theorem Gram.Sum.joinRight {s l r : Gram ℝ} (h : Gram.Sum s l r) (u : Gram ℝ) :
    Gram.Sum (u.join s) (u.join l) (u.join r) := by
  simpa only [Gram.join_comm u] using h.joinLeft u

def dataProfile : {m : ℕ} → Copy m → Gram ℝ
  | 0, _ => ⟨1, 1, 1, 0⟩
  | _ + 1, (e, t) => (blockProfile e).real.join (dataProfile t)

/-- The Gram profile of any partial data record is valid. -/
private theorem data_valid {m : ℕ} (t : Copy m) : (dataProfile t).Valid := by
  induction m with
  | zero => exact ⟨by norm_num [dataProfile], by norm_num [dataProfile], by norm_num [dataProfile]⟩
  | succ m ih =>
    obtain ⟨e, ts⟩ := t
    obtain ⟨hp, hq, hc⟩ := block_valid e
    exact (Gram.real_valid hp hq hc).join (ih ts)

/-- A legal data measurement splits its aggregate Gram profile. -/
private theorem data_split {m : ℕ} {s l r : Copy m} (h : Copy.Step s l r) :
    Gram.Sum (dataProfile s) (dataProfile l) (dataProfile r) := by
  induction h with
  | first e xs i a h => exact (block_split_profile e i a h).real.joinLeft (dataProfile xs)
  | rest e _ ih => exact ih.joinRight (blockProfile e).real

/-- Both diagonal components of the unmeasured data profile are one. -/
private theorem data_initial (m : ℕ) :
    (dataProfile (Copy.initial m)).p = 1 ∧ (dataProfile (Copy.initial m)).q = 1 := by
  have h : (blockProfile Effect.initial).p = 1 ∧
      (blockProfile Effect.initial).q = 1 := by decide +kernel
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp [Copy.initial, dataProfile, h.1, h.2, Gram.real, Gram.join, ih.1, ih.2]

def targetProfile {m : ℕ} (s : Path m) : Gram ℝ :=
  (hubProfile s.1).real.join (dataProfile s.2)

/-- The coherent two-hub target's full cylinder mass, with the interference
between the unnormalized hub |00>+|01>+|10> and |11> kept explicitly. -/
def targetMass {m : ℕ} (s : Path m) : ℝ :=
  let g := targetProfile s
  (g.p + g.q + 2 * g.re) / 4

/-- The joint hub and data target profile satisfies the Gram constraints. -/
private theorem target_valid {m : ℕ} (s : Path m) : (targetProfile s).Valid := by
  obtain ⟨hp, hq, hc⟩ := hub_valid s.1
  exact (Gram.real_valid hp hq hc).join (data_valid s.2)

/-- The coherent cylinder masses are nonnegative even in the presence of interference. -/
theorem target_nonneg {m : ℕ} (s : Path m) : 0 ≤ targetMass s := by
  let g := targetProfile s
  have h := target_valid s
  change 0 ≤ (g.p + g.q + 2 * g.re) / 4
  apply div_nonneg _ (by norm_num)
  by_contra! hn
  have hf : 0 < g.p + g.q - 2 * g.re := by linarith [h.p_nonneg, h.q_nonneg]
  have hneg := mul_neg_of_neg_of_pos hn hf
  nlinarith only [hneg, h.cs, sq_nonneg (g.p - g.q), sq_nonneg g.im]

/-- The two outcomes of a fresh Pauli read partition the coherent cylinder mass. -/
theorem target_split {m : ℕ} {s l r : Path m} (h : PathStep s l r) :
    targetMass l + targetMass r = targetMass s := by
  have hg : Gram.Sum (targetProfile s) (targetProfile l) (targetProfile r) := by
    cases h with
    | hub h t i a hf => exact (hub_split h i a hf).real.joinLeft (dataProfile t)
    | data h step => exact (data_split step).joinRight (hubProfile h).real
  obtain ⟨hp, hq, hr, _⟩ := hg
  unfold targetMass
  linarith

/-- The coherent target law is normalized at the empty record. -/
theorem target_initial (m : ℕ) : targetMass (initialPath m) = 1 := by
  have hh : hubProfile hubInitial = ⟨3, 1, 0, 0⟩ := by decide +kernel
  norm_num [targetMass, targetProfile, initialPath, hh, (data_initial m).1,
    (data_initial m).2, Gram.real, Gram.join]

/-- The common target branch is the explicit coherent Born law of the two-hub phase. -/
def coherentTarget (m : ℕ) : CommonLaw m :=
  ⟨targetMass, target_nonneg, target_initial m, target_split⟩

/-- The coherent two-hub mixtures at the original thresholds require a linear
YES-side expected draw count against finite interleaved Pauli strategies. -/
theorem coherent_connected_lower_bound {m : ℕ} (hm : 0 < m)
    (π : Protocol (connectedTrial hm (coherentTarget m)) [])
    (hy : 2 / 3 ≤ π.run.y) (hn : 2 / 3 ≤ π.run.rn) :
    75 * (m : ℝ) / 64 ≤ π.run.cost :=
  connected_lower_bound hm (coherentTarget m) π hy hn

/-- The same linear lower bound holds for almost surely stopping policies,
with the expected draw count interpreted as an extended nonnegative real. -/
theorem coherent_stopping_lower_bound {m : ℕ} (hm : 0 < m)
    (π : Policy (connectedTrial hm (coherentTarget m))) (halt : π.StopsAlmostSurely)
    {yes no : ℝ}
    (hy : Tendsto (fun k => (π.cap false k).run.y) atTop (𝓝 yes))
    (hn : Tendsto (fun k => (π.cap true k).run.rn) atTop (𝓝 no))
    (hy₂ : 2 / 3 ≤ yes) (hn₂ : 2 / 3 ≤ no) :
    ENNReal.ofReal (75 * (m : ℝ) / 64) ≤ π.expectedCopies := by
  by_cases htop : π.expectedCopies = ⊤
  · rw [htop]
    exact le_top
  have hc := (stopping_charge_bound π halt hy hn hy₂ hn₂).resolve_left htop
  change 2 / 9 ≤ connectedRate m * π.expectedCopies.toReal at hc
  have hh : 0 < (675 : ℝ) * m := by positivity
  unfold connectedRate at hc
  have h' := (le_div_iff₀ hh).mp (show
      2 / 9 ≤ (128 * π.expectedCopies.toReal) / (675 * (m : ℝ)) by
    rwa [div_mul_eq_mul_div] at hc)
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  linarith

end
end HypergraphS147.Connected
