module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Parity
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147.L17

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
  ⟨baseRat e, evenRat e, oddRat e, deltaRat e, blockPotential e⟩

def Stats.join (a b : Stats) : Stats :=
  ⟨a.p * b.p, a.y * b.p + a.p * b.y, a.n * b.p + a.p * b.n,
    a.d * b.p + a.p * b.d, a.v * b.p + 2 * a.d * b.d + a.p * b.v⟩

structure Stats.Valid (s : Stats) : Prop where
  p_nonneg : 0 ≤ s.p
  y_lower : 0 ≤ s.y
  n_lower : 0 ≤ s.n
  difference : s.y - s.n = s.d / 4
  second : s.d ^ 2 ≤ s.p * s.v
  zero : s.p = 0 → s.v = 0

/-- A valid potential is nonnegative. -/
theorem Stats.Valid.v_nonneg {s : Stats} (h : s.Valid) : 0 ≤ s.v := by
  rcases h.p_nonneg.eq_or_lt with hp | hp
  · rw [h.zero hp.symm]
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg s.d).trans h.second) hp

/-- The parity difference vanishes wherever the reference mass is zero. -/
theorem Stats.Valid.d_zero {s : Stats} (h : s.Valid) (hp : s.p = 0) :
    s.d = 0 := by
  have hd := h.second
  rw [hp, zero_mul] at hd
  nlinarith

/-- The empty set of data blocks has valid statistics. -/
theorem Stats.unit_valid : Stats.unit.Valid := by
  constructor <;> norm_num [Stats.unit]

/-- A single CCZ block has valid statistics. -/
theorem Stats.block_valid (e : Effect) : (Stats.block e).Valid := by
  obtain ⟨hp, hy, hn, hd, _, hv, hz⟩ := block_bounds e
  constructor
  · change 0 ≤ (baseRat e : ℝ)
    exact_mod_cast hp
  · change 0 ≤ (evenRat e : ℝ)
    exact_mod_cast hy
  · change 0 ≤ (oddRat e : ℝ)
    exact_mod_cast hn
  · change (evenRat e : ℝ) - (oddRat e : ℝ) = (deltaRat e : ℝ) / 4
    exact_mod_cast hd
  · change (deltaRat e : ℝ) ^ 2 ≤ (baseRat e : ℝ) * (blockPotential e : ℝ)
    simpa only [Rat.cast_pow, Rat.cast_mul] using
      (Rat.cast_le.mpr hv :
        (((deltaRat e ^ 2 : ℚ) : ℝ)) ≤ ((baseRat e * blockPotential e : ℚ) : ℝ))
  · intro he
    change (baseRat e : ℝ) = 0 at he
    change (blockPotential e : ℝ) = 0
    have he' : baseRat e = 0 := by exact_mod_cast he
    exact_mod_cast hz he'

/-- Tensoring block data preserves validity and includes the cross terms. -/
theorem Stats.Valid.join {a b : Stats} (ha : a.Valid) (hb : b.Valid) :
    (a.join b).Valid := by
  constructor
  · exact mul_nonneg ha.p_nonneg hb.p_nonneg
  · exact add_nonneg (mul_nonneg ha.y_lower hb.p_nonneg) (mul_nonneg ha.p_nonneg hb.y_lower)
  · exact add_nonneg (mul_nonneg ha.n_lower hb.p_nonneg) (mul_nonneg ha.p_nonneg hb.n_lower)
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

/-- A split on the left preserves the product statistics. -/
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

/-- A split on the right preserves the product statistics. -/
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

/-- Every partial Pauli outcome on the blocks has valid statistics. -/
theorem Copy.valid : {m : ℕ} → (x : Copy m) → x.stat.Valid
  | 0, _ => Stats.unit_valid
  | m + 1, (e, xs) => by
    simpa [Copy.stat] using (Stats.block_valid e).join (Copy.valid xs)

inductive Copy.Step : {m : ℕ} → Copy m → Copy m → Copy m → Prop
  | first {m : ℕ} (e : Effect) (xs : Copy m) (i : Fin 3) (a : Axis) (h : e.get i = .empty) :
    Step (m := m + 1) (e, xs) (e.set i a.plus, xs) (e.set i a.minus, xs)
  | rest {m : ℕ} (e : Effect) {s l r : Copy m} (h : Step s l r) :
    Step (m := m + 1) (e, s) (e, l) (e, r)

/-- One fresh Pauli split preserves masses and contracts the product potential. -/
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

/-- The initial data potential is 256/9 per block. -/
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

end
end HypergraphS147.L17
