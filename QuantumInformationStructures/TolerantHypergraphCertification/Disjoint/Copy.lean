module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Block
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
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

/-- Product reference mass, two unnormalized single-replacement masses,
parity difference numerator, and a second-moment potential. -/
structure Stats where
  p : ℝ
  y : ℝ
  n : ℝ
  d : ℝ
  v : ℝ

def Stats.unit : Stats := ⟨1, 0, 0, 0, 0⟩

def Stats.block (e : Effect) : Stats :=
  ⟨baseRat e, yesRat e, noRat e, deltaRat e, blockPotential e⟩

def Stats.join (a b : Stats) : Stats :=
  ⟨a.p * b.p, a.y * b.p + a.p * b.y, a.n * b.p + a.p * b.n,
    a.d * b.p + a.p * b.d, a.v * b.p + 2 * a.d * b.d + a.p * b.v⟩

structure Stats.Valid (k : ℕ) (s : Stats) : Prop where
  p_nonneg : 0 ≤ s.p
  y_lower : (19 / 20) * k * s.p ≤ s.y
  n_lower : (47 / 50) * k * s.p ≤ s.n
  difference : s.y - s.n = s.d / 100
  second : s.d ^ 2 ≤ s.p * s.v
  zero : s.p = 0 → s.v = 0

/-- A valid block statistic has nonnegative second-moment potential. -/
theorem Stats.Valid.v_nonneg {k : ℕ} {s : Stats} (h : s.Valid k) : 0 ≤ s.v := by
  rcases h.p_nonneg.eq_or_lt with hp | hp
  · rw [h.zero hp.symm]
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg s.d).trans h.second) hp

/-- The parity contrast vanishes when the reference statistic has zero mass. -/
theorem Stats.Valid.d_zero {k : ℕ} {s : Stats} (h : s.Valid k) (hp : s.p = 0) :
    s.d = 0 := by
  have hd := h.second
  rw [hp, zero_mul] at hd
  nlinarith

/-- The empty product satisfies the statistic invariants for zero blocks. -/
theorem Stats.unit_valid : Stats.unit.Valid 0 := by
  constructor <;> norm_num [Stats.unit]

/-- The exact local certificate establishes validity for a single block. -/
theorem Stats.block_valid (e : Effect) : (Stats.block e).Valid 1 := by
  obtain ⟨hp, hy, hn, hd, _, hv, hz⟩ := block_bounds e
  constructor
  · change 0 ≤ (baseRat e : ℝ)
    exact_mod_cast hp
  · simpa only [Stats.block, Nat.cast_one, mul_one, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      using (Rat.cast_le.mpr hy : (((19 / 20 : ℚ) * baseRat e : ℚ) : ℝ) ≤ (yesRat e : ℝ))
  · simpa only [Stats.block, Nat.cast_one, mul_one, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      using (Rat.cast_le.mpr hn : (((47 / 50 : ℚ) * baseRat e : ℚ) : ℝ) ≤ (noRat e : ℝ))
  · change (yesRat e : ℝ) - (noRat e : ℝ) = (deltaRat e : ℝ) / 100
    exact_mod_cast hd
  · change (deltaRat e : ℝ) ^ 2 ≤ (baseRat e : ℝ) * (blockPotential e : ℝ)
    exact_mod_cast hv
  · intro he
    change (baseRat e : ℝ) = 0 at he
    change (blockPotential e : ℝ) = 0
    have he' : baseRat e = 0 := by exact_mod_cast he
    exact_mod_cast hz he'

/-- Joining independent block groups preserves validity at the combined size. -/
theorem Stats.Valid.join {i j : ℕ} {a b : Stats} (ha : a.Valid i) (hb : b.Valid j) :
    (a.join b).Valid (i + j) := by
  constructor
  · exact mul_nonneg ha.p_nonneg hb.p_nonneg
  · dsimp [Stats.join]
    push_cast
    calc
      _ = ((19 / 20 : ℝ) * i * a.p) * b.p + a.p * ((19 / 20 : ℝ) * j * b.p) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha.y_lower hb.p_nonneg)
        (mul_le_mul_of_nonneg_left hb.y_lower ha.p_nonneg)
  · dsimp [Stats.join]
    push_cast
    calc
      _ = ((47 / 50 : ℝ) * i * a.p) * b.p + a.p * ((47 / 50 : ℝ) * j * b.p) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha.n_lower hb.p_nonneg)
        (mul_le_mul_of_nonneg_left hb.n_lower ha.p_nonneg)
  · dsimp [Stats.join]
    calc
      _ = (a.y - a.n) * b.p + a.p * (b.y - b.n) := by ring
      _ = _ := by rw [ha.difference, hb.difference]; ring
  · apply sub_nonneg.mp
    dsimp [Stats.join]
    calc
      _ = b.p ^ 2 * (a.p * a.v - a.d ^ 2) + a.p ^ 2 * (b.p * b.v - b.d ^ 2) := by ring
      _ ≥ 0 := add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha.second))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb.second))
  · intro hz
    rcases mul_eq_zero.mp hz with h | h
    · simp [Stats.join, h, ha.d_zero h, ha.zero h]
    · simp [Stats.join, h, hb.d_zero h, hb.zero h]

structure Stats.Split (s l r : Stats) : Prop where
  p_eq : l.p + r.p = s.p
  y_eq : l.y + r.y = s.y
  n_eq : l.n + r.n = s.n
  d_eq : l.d + r.d = s.d
  v_le : l.v + r.v ≤ s.v

/-- A split in the left factor still conserves masses after adjoining a fixed right factor. -/
theorem Stats.Split.joinLeft {s l r : Stats} (h : s.Split l r) {b : Stats}
    (hb : 0 ≤ b.p) : (s.join b).Split (l.join b) (r.join b) := by
  rcases h with ⟨hp, hy, hn, hd, hv⟩
  constructor <;> dsimp [Stats.join]
  · rw [← add_mul, hp]
  · rw [← hp, ← hy]; ring
  · rw [← hp, ← hn]; ring
  · rw [← hp, ← hd]; ring
  · calc
      _ = (l.v + r.v) * b.p + 2 * (l.d + r.d) * b.d + (l.p + r.p) * b.v := by ring
      _ ≤ _ := by rw [hd, hp]; gcongr

/-- A split in the right factor still conserves masses after adjoining a fixed left factor. -/
theorem Stats.Split.joinRight {s l r : Stats} (h : s.Split l r) {a : Stats}
    (ha : 0 ≤ a.p) : (a.join s).Split (a.join l) (a.join r) := by
  rcases h with ⟨hp, hy, hn, hd, hv⟩
  constructor <;> dsimp [Stats.join]
  · rw [← mul_add, hp]
  · rw [← hp, ← hy]; ring
  · rw [← hp, ← hn]; ring
  · rw [← hp, ← hd]; ring
  · calc
      _ = a.v * (l.p + r.p) + 2 * a.d * (l.d + r.d) + a.p * (l.v + r.v) := by ring
      _ ≤ _ := by rw [hp, hd]; gcongr

def Copy : ℕ → Type
  | 0 => Unit
  | m + 1 => Effect × Copy m

def Copy.initial : (m : ℕ) → Copy m
  | 0 => ()
  | m + 1 => (Effect.initial, Copy.initial m)

def Copy.stat : {m : ℕ} → Copy m → Stats
  | 0, _ => Stats.unit
  | _ + 1, (e, xs) => (Stats.block e).join xs.stat

/-- The statistic of every partial single-copy record is valid. -/
theorem Copy.valid : {m : ℕ} → (x : Copy m) → x.stat.Valid m
  | 0, _ => Stats.unit_valid
  | m + 1, (e, xs) => by
    simpa [Copy.stat, Nat.add_comm] using (Stats.block_valid e).join (Copy.valid xs)

inductive Copy.Step : {m : ℕ} → Copy m → Copy m → Copy m → Prop
  | first {m : ℕ} (e : Effect) (xs : Copy m) (i : Fin 3) (a : Axis) (h : e.get i = .empty) :
    Step (m := m + 1) (e, xs) (e.set i a.plus, xs) (e.set i a.minus, xs)
  | rest {m : ℕ} (e : Effect) {s l r : Copy m} (h : Step s l r) :
    Step (m := m + 1) (e, s) (e, l) (e, r)

/-- A legal first measurement induces a split of the copy statistic. -/
theorem Copy.Step.stat {m : ℕ} {s l r : Copy m} (h : Step s l r) :
    s.stat.Split l.stat r.stat := by
  induction h with
  | first e xs i a h =>
    apply Stats.Split.joinLeft _ xs.valid.p_nonneg
    obtain ⟨hp, hy, hn, hd, hv⟩ := block_split e i a h
    constructor
    · simpa only [Stats.block, ← Rat.cast_add] using congrArg (fun q : ℚ => (q : ℝ)) hp
    · simpa only [Stats.block, ← Rat.cast_add] using congrArg (fun q : ℚ => (q : ℝ)) hy
    · simpa only [Stats.block, ← Rat.cast_add] using congrArg (fun q : ℚ => (q : ℝ)) hn
    · simpa only [Stats.block, ← Rat.cast_add] using congrArg (fun q : ℚ => (q : ℝ)) hd
    · change (blockPotential (e.set i a.plus) : ℝ) + (blockPotential (e.set i a.minus) : ℝ)
        ≤ (blockPotential e : ℝ)
      exact_mod_cast hv
  | rest e _ ih =>
    exact ih.joinRight (Stats.block_valid e).p_nonneg

/-- Before measurement, the copy statistic has zero contrast and additive potential. -/
theorem Copy.initial_stat (m : ℕ) :
    (Copy.initial m).stat = ⟨1, m, m, 0, m * (256 / 9)⟩ := by
  induction m with
  | zero => norm_num [Copy.initial, Copy.stat, Stats.unit]
  | succ m ih =>
    obtain ⟨hp, hy, hn, hd, hv⟩ := block_initial
    have hblock : Stats.block Effect.initial = ⟨1, 1, 1, 0, 256 / 9⟩ := by
      simp [Stats.block, hp, hy, hn, hd, hv]
    simp only [Copy.initial, Copy.stat, ih, hblock, Stats.join, Nat.cast_succ]
    congr 1 <;> ring

def Copy.yes {m : ℕ} (s : Copy m) : ℝ := s.stat.y / m
def Copy.no {m : ℕ} (s : Copy m) : ℝ := s.stat.n / m
def Copy.charge {m : ℕ} (s : Copy m) : ℝ := s.stat.v / (9400 * (m : ℝ) ^ 2)

def rate (m : ℕ) : ℝ := 32 / (10575 * (m : ℝ))

/-- The YES–NO mass difference is the scaled copy parity contrast. -/
theorem Copy.difference {m : ℕ} (s : Copy m) : s.yes - s.no = s.stat.d / (100 * m) := by
  rw [Copy.yes, Copy.no, ← sub_div, s.valid.difference, div_div]

/-- The YES mass dominates the stated multiple of the reference mass. -/
theorem Copy.yes_lower {m : ℕ} (hm : 0 < m) (s : Copy m) : (19 / 20) * s.stat.p ≤ s.yes := by
  rw [Copy.yes, le_div_iff₀ (Nat.cast_pos.mpr hm)]
  convert s.valid.y_lower using 1
  ring

/-- The NO mass dominates the stated multiple of the reference mass. -/
theorem Copy.no_lower {m : ℕ} (hm : 0 < m) (s : Copy m) : (47 / 50) * s.stat.p ≤ s.no := by
  rw [Copy.no, le_div_iff₀ (Nat.cast_pos.mpr hm)]
  convert s.valid.n_lower using 1
  ring

/-- An empty copy has unit hypothesis masses and the stated information charge. -/
theorem Copy.initial_laws {m : ℕ} (hm : 0 < m) :
    (Copy.initial m).yes = 1 ∧ (Copy.initial m).no = 1 ∧ (Copy.initial m).charge = rate m := by
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Copy.yes, Copy.no, Copy.charge, Copy.initial_stat, div_self hn, true_and, rate]
  field_simp
  ring

/-- The copy information charge bounds the squared mass difference weighted by the NO mass. -/
theorem Copy.charge_bound {m : ℕ} (hm : 0 < m) (s : Copy m) :
    (s.yes - s.no) ^ 2 ≤ s.no * s.charge := by
  have hv := s.valid.v_nonneg
  have hmul := mul_le_mul_of_nonneg_right (s.no_lower hm) hv
  have hh : (47 / 50 : ℝ) * s.stat.d ^ 2 ≤ s.no * s.stat.v := by
    calc
      _ ≤ (47 / 50 : ℝ) * (s.stat.p * s.stat.v) := by gcongr; exact s.valid.second
      _ = (47 / 50 : ℝ) * s.stat.p * s.stat.v := by ring
      _ ≤ _ := hmul
  have hn : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [s.difference, Copy.charge, div_pow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (100 * (m : ℝ)) ^ 2 by positivity)
    using 1
  ring

/-- Both hypothesis masses are nonnegative and have common support. -/
theorem Copy.support {m : ℕ} (hm : 0 < m) (s : Copy m) :
    0 ≤ s.yes ∧ 0 ≤ s.no ∧ (s.yes = 0 ↔ s.no = 0) := by
  have hy := s.yes_lower hm
  have hn := s.no_lower hm
  have hp := s.valid.p_nonneg
  refine ⟨by linarith, by linarith, ?_⟩
  suffices h : s.stat.p = 0 → s.yes = s.no by
    constructor
    · intro h0
      have he : s.stat.p = 0 := by linarith
      rw [← h he, h0]
    · intro h0
      have he : s.stat.p = 0 := by linarith
      rw [h he, h0]
  intro h0
  exact sub_eq_zero.mp (by rw [s.difference, s.valid.d_zero h0, zero_div])

/-- A first measurement conserves both hypothesis masses and does not increase copy charge. -/
theorem Copy.Step.laws {m : ℕ} {s l r : Copy m} (h : Step s l r) :
    l.yes + r.yes = s.yes ∧ l.no + r.no = s.no ∧ l.charge + r.charge ≤ s.charge := by
  obtain ⟨_, hy, hn, _, hv⟩ := h.stat
  refine ⟨?_, ?_, ?_⟩
  · simp [Copy.yes, ← add_div, hy]
  · simp [Copy.no, ← add_div, hn]
  · simp only [Copy.charge, ← add_div]
    gcongr

end
end HypergraphCert
