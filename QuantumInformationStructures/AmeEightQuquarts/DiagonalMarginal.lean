module

public import Init

/-!

# Diagonal eight-ququart candidate: exact marginal obstruction

Pinned source: Formal Conjectures `OpenQuantumProblems/35.lean` at
`1944481b0c71d78f034d998f01d1dd42a46d7c92`. There `IsAME` asks for an
`L²`-normalized vector such that every party permutation has a maximally mixed
reduction on the first `n / 2` parties. For `(n, d) = (8, 4)` that first block
has size `4`, so each computational diagonal entry of a passing reduction equals
`1 / 4 ^ 4 = 1 / 256`.

This module does not import that file. The pinned development still leaves
`ame_8_4_open` open. The certificate below is the
integer shadow of one normalized candidate, the diagonal (generalized GHZ)
state with amplitude `1 / 2` on the four constant strings and `0` elsewhere.

Write `raw t = 1` when `t < 4 ^ 8` is constant in base `4`, and `0` otherwise.
The normalized state has squared amplitude `raw t / 4`. Consequently:

* the squared norm is `(rangeSum raw) / 4`;
* the identity-cut diagonal entry on a block `x` is
  `(rangeSum_z raw (x + 4 ^ 4 * z)) / 4`;
* equality with `1 / 256` clears to `4 ^ 4 * (that raw mass) = rangeSum raw`.

The constant block `x = 0` has raw mass `1`, while the raw norm is `4`, and
`4 ^ 4 * 1 ≠ 4`. The same state has one-party raw mass `1` for every symbol, and
`4 * 1 = 4`, so the one-party diagonal matches `I / 4`. Existence of some other
vector is not discussed.
-/

public section

namespace QuantumInformationStructures.AmeEightQuquarts

/-- The `k`-th base-`4` digit of `t`. -/
def digit (t k : Nat) : Nat :=
  (t / 4 ^ k) % 4

/-- Horner form of the length-`m` constant base-`4` string with digit `a`. -/
def rep : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => a + 4 * rep a m

/-- Every base-`4` digit is strictly less than `4`. -/
theorem digit_lt (t k : Nat) : digit t k < 4 := by
  unfold digit
  exact Nat.mod_lt _ (by decide)

/-- A positive power of four. -/
theorem four_pow_pos (k : Nat) : 0 < 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h4 : 0 < 4 := by decide
    exact Nat.mul_pos ih h4

/-- Dividing out one base-`4` place shifts the digit index. -/
theorem digit_shift (t k : Nat) : digit (t / 4) k = digit t (k + 1) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- A remainder strictly less than `4` does not change integer division by `4`. -/
theorem div_slot (a r : Nat) (ha : a < 4) : (a + 4 * r) / 4 = r := by
  have h : (a + r * 4) / 4 = a / 4 + r := Nat.add_mul_div_right a r (by decide)
  rw [show 4 * r = r * 4 by rw [Nat.mul_comm]]
  rw [h, Nat.div_eq_of_lt ha, Nat.zero_add]

/-- A remainder strictly less than `4` is the residue of `a + 4 * r`. -/
theorem mod_slot (a r : Nat) (ha : a < 4) : (a + 4 * r) % 4 = a := by
  rw [show a + 4 * r = r * 4 + a by rw [Nat.add_comm, Nat.mul_comm]]
  exact Nat.mul_add_mod_of_lt ha

/-- The constant string of length `m` really does have every digit equal to `a`. -/
theorem digit_rep (a m k : Nat) (ha : a < 4) (hk : k < m) : digit (rep a m) k = a := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      rw [rep, digit, Nat.pow_zero, Nat.div_one, mod_slot a (rep a m) ha]
    | succ k =>
      have hk' : k < m := by omega
      rw [← digit_shift, rep, div_slot a (rep a m) ha]
      exact ih k hk'

/-- The zero symbol produces the zero string. -/
theorem rep_zero (m : Nat) : rep 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rep, ih]

/-- Constant strings are strictly shorter than the full `4 ^ m` window. -/
theorem rep_lt (a m : Nat) (ha : a < 4) : rep a m < 4 ^ m := by
  induction m with
  | zero =>
    rw [rep, Nat.pow_zero]
    decide
  | succ m ih =>
    rw [rep, Nat.pow_succ]
    have hle : rep a m + 1 ≤ 4 ^ m := Nat.succ_le_of_lt ih
    have hmul : 4 * (rep a m + 1) ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 hle
    have hexp : 4 * (rep a m + 1) = 4 * rep a m + 4 := by omega
    have hstrict : a + 4 * rep a m < 4 + 4 * rep a m := by omega
    have hcomm : 4 + 4 * rep a m = 4 * (rep a m + 1) := by omega
    have hreorder : 4 ^ m * 4 = 4 * 4 ^ m := by rw [Nat.mul_comm]
    omega

/-- If every base-`4` digit equals `a`, the string is the constant Horner value. -/
theorem eq_rep_of_digits (m t a : Nat) (_ha : a < 4) (ht : t < 4 ^ m)
    (h : ∀ k, k < m → digit t k = a) : t = rep a m := by
  induction m generalizing t with
  | zero =>
    rw [rep]
    have ht0 : t < 1 := by simpa [Nat.pow_zero] using ht
    omega
  | succ m ih =>
    have hmod : t % 4 = a := by
      have hd0 : digit t 0 = a := h 0 (by omega)
      simpa [digit, Nat.pow_zero, Nat.div_one] using hd0
    have hdiv : t / 4 < 4 ^ m := by
      have ht' : t < 4 ^ m * 4 := by simpa [Nat.pow_succ] using ht
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 ht'
    have hdig : ∀ k, k < m → digit (t / 4) k = a := by
      intro k hk
      rw [digit_shift]
      exact h (k + 1) (by omega)
    have ih' : t / 4 = rep a m := ih (t / 4) hdiv hdig
    have hsplit : t = t % 4 + 4 * (t / 4) := (Nat.mod_add_div t 4).symm
    rw [hsplit, hmod, ih', rep]

/-- Eight parties are constant when digits `1` through `7` repeat digit `0`. -/
abbrev const8 (t : Nat) : Prop :=
  digit t 1 = digit t 0 ∧ digit t 2 = digit t 0 ∧ digit t 3 = digit t 0 ∧
    digit t 4 = digit t 0 ∧ digit t 5 = digit t 0 ∧ digit t 6 = digit t 0 ∧
    digit t 7 = digit t 0

/-- `const8` is agreement of all eight digits. -/
theorem digits_of_const8 (t k : Nat) (h : const8 t) (hk : k < 8) :
    digit t k = digit t 0 := by
  match k with
  | 0 => rfl
  | 1 => exact h.1
  | 2 => exact h.2.1
  | 3 => exact h.2.2.1
  | 4 => exact h.2.2.2.1
  | 5 => exact h.2.2.2.2.1
  | 6 => exact h.2.2.2.2.2.1
  | 7 => exact h.2.2.2.2.2.2
  | k + 8 => omega

/-- Every constant length-`8` string satisfies `const8`. -/
theorem const8_rep (a : Nat) (ha : a < 4) : const8 (rep a 8) := by
  have hd : ∀ k, k < 8 → digit (rep a 8) k = a := fun k hk => digit_rep a 8 k ha hk
  have h0 : digit (rep a 8) 0 = a := hd 0 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd 1 (by decide), h0]
  · rw [hd 2 (by decide), h0]
  · rw [hd 3 (by decide), h0]
  · rw [hd 4 (by decide), h0]
  · rw [hd 5 (by decide), h0]
  · rw [hd 6 (by decide), h0]
  · rw [hd 7 (by decide), h0]

/-- Raw support of the diagonal candidate: `1` on constant strings below `4 ^ 8`. -/
def raw (t : Nat) : Nat :=
  if t < 4 ^ 8 ∧ const8 t then 1 else 0

/-- The raw indicator is either `0` or `1`. -/
theorem raw_dichotomy (t : Nat) : raw t = 0 ∨ raw t = 1 := by
  unfold raw
  split <;> simp

/-- A raw value other than `1` is `0`. -/
theorem raw_eq_zero_of_ne_one {t : Nat} (h : raw t ≠ 1) : raw t = 0 := by
  rcases raw_dichotomy t with h0 | h1
  · exact h0
  · exact absurd h1 h

/-- A raw hit lies on a constant string inside the `4 ^ 8` window. -/
theorem raw_cond {t : Nat} (h : raw t = 1) : t < 4 ^ 8 ∧ const8 t := by
  unfold raw at h
  by_cases hcond : t < 4 ^ 8 ∧ const8 t
  · exact hcond
  · rw [ite_eq_right hcond] at h
    omega

/-- A raw hit is exactly the constant string of its first digit. -/
theorem raw_support {t : Nat} (h : raw t = 1) : t = rep (digit t 0) 8 := by
  obtain ⟨hlt, hc⟩ := raw_cond h
  have ha : digit t 0 < 4 := digit_lt t 0
  exact eq_rep_of_digits 8 t (digit t 0) ha hlt fun k hk => digits_of_const8 t k hc hk

/-- Each of the four constant strings is a raw hit. -/
theorem raw_rep (a : Nat) (ha : a < 4) : raw (rep a 8) = 1 := by
  rw [raw, ite_eq_left ⟨rep_lt a 8 ha, const8_rep a ha⟩]

/-- Distinct symbols give distinct constant strings. -/
theorem rep_ne_of_digit (a b : Nat) (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    rep a 8 ≠ rep b 8 := by
  intro h
  have ha0 : digit (rep a 8) 0 = a := digit_rep a 8 0 ha (by decide)
  have hb0 : digit (rep b 8) 0 = b := digit_rep b 8 0 hb (by decide)
  exact hne (by rw [← ha0, ← hb0, h])

/-- The raw indicator is the sum of the four constant-string indicators. -/
theorem raw_eq_indicators (t : Nat) :
    raw t =
      (if t = rep 0 8 then 1 else 0) + (if t = rep 1 8 then 1 else 0) +
        (if t = rep 2 8 then 1 else 0) + (if t = rep 3 8 then 1 else 0) := by
  by_cases hr : raw t = 1
  · have heq : t = rep (digit t 0) 8 := raw_support hr
    have hcases :
        digit t 0 = 0 ∨ digit t 0 = 1 ∨ digit t 0 = 2 ∨ digit t 0 = 3 := by
      have ha : digit t 0 < 4 := digit_lt t 0
      omega
    rcases hcases with h0 | h1 | h2 | h3
    · have ht : t = rep 0 8 := by simpa [h0] using heq
      rw [hr, ht, ite_eq_left rfl]
      rw [ite_eq_right (rep_ne_of_digit 0 1 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 0 2 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 0 3 (by decide) (by decide) (by decide))]
    · have ht : t = rep 1 8 := by simpa [h1] using heq
      rw [hr, ht]
      rw [ite_eq_right (rep_ne_of_digit 1 0 (by decide) (by decide) (by decide))]
      rw [ite_eq_left rfl]
      rw [ite_eq_right (rep_ne_of_digit 1 2 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 1 3 (by decide) (by decide) (by decide))]
    · have ht : t = rep 2 8 := by simpa [h2] using heq
      rw [hr, ht]
      rw [ite_eq_right (rep_ne_of_digit 2 0 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 2 1 (by decide) (by decide) (by decide))]
      rw [ite_eq_left rfl]
      rw [ite_eq_right (rep_ne_of_digit 2 3 (by decide) (by decide) (by decide))]
    · have ht : t = rep 3 8 := by simpa [h3] using heq
      rw [hr, ht]
      rw [ite_eq_right (rep_ne_of_digit 3 0 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 3 1 (by decide) (by decide) (by decide))]
      rw [ite_eq_right (rep_ne_of_digit 3 2 (by decide) (by decide) (by decide))]
      rw [ite_eq_left rfl]
  · have hne0 : t ≠ rep 0 8 := by
      intro ht
      exact hr (by simpa [ht] using raw_rep 0 (by decide))
    have hne1 : t ≠ rep 1 8 := by
      intro ht
      exact hr (by simpa [ht] using raw_rep 1 (by decide))
    have hne2 : t ≠ rep 2 8 := by
      intro ht
      exact hr (by simpa [ht] using raw_rep 2 (by decide))
    have hne3 : t ≠ rep 3 8 := by
      intro ht
      exact hr (by simpa [ht] using raw_rep 3 (by decide))
    rw [raw_eq_zero_of_ne_one hr, ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hne2,
      ite_eq_right hne3]

/-- Sum `f 0 + … + f (n - 1)`, with the summand at the high end added first. -/
def rangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f n + rangeSum n f

/-- Sums agree when the summands agree on the summation window. -/
theorem rangeSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rangeSum
    rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- `rangeSum` is additive in the summand. -/
theorem rangeSum_add (n : Nat) (f g : Nat → Nat) :
    rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rangeSum
    rw [ih]
    change (f n + g n) + (rangeSum n f + rangeSum n g) =
      (f n + rangeSum n f) + (g n + rangeSum n g)
    omega

/-- A window of zeros sums to zero. -/
theorem rangeSum_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    rangeSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rangeSum
    rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- An indicator of one index inside the window sums to `1`. -/
theorem rangeSum_indicator {n a : Nat} (ha : a < n) :
    rangeSum n (fun i => if i = a then 1 else 0) = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    unfold rangeSum
    change (if n = a then 1 else 0) + rangeSum n (fun i => if i = a then 1 else 0) = 1
    by_cases h : a < n
    · have hne : n ≠ a := by omega
      rw [ite_eq_right hne, Nat.zero_add]
      exact ih h
    · have heq : a = n := by omega
      subst heq
      rw [ite_eq_left rfl]
      have htail : rangeSum a (fun i => if i = a then 1 else 0) = 0 := by
        apply rangeSum_zero
        intro i hi
        rw [ite_eq_right (Nat.ne_of_lt hi)]
      rw [htail, Nat.add_zero]

/-- The diagonal candidate has raw norm `4`: one hit for each local symbol. -/
theorem raw_norm : rangeSum (4 ^ 8) raw = 4 := by
  let i0 : Nat → Nat := fun t => if t = rep 0 8 then 1 else 0
  let i1 : Nat → Nat := fun t => if t = rep 1 8 then 1 else 0
  let i2 : Nat → Nat := fun t => if t = rep 2 8 then 1 else 0
  let i3 : Nat → Nat := fun t => if t = rep 3 8 then 1 else 0
  have hcongr :
      rangeSum (4 ^ 8) raw =
        rangeSum (4 ^ 8) (fun t => i0 t + i1 t + i2 t + i3 t) := by
    apply rangeSum_congr
    intro t _
    simpa [i0, i1, i2, i3] using raw_eq_indicators t
  have hadd :
      rangeSum (4 ^ 8) (fun t => i0 t + i1 t + i2 t + i3 t) =
        rangeSum (4 ^ 8) i0 + rangeSum (4 ^ 8) i1 + rangeSum (4 ^ 8) i2 +
          rangeSum (4 ^ 8) i3 := by
    have h3 := rangeSum_add (4 ^ 8) (fun t => i0 t + i1 t + i2 t) i3
    have h2 := rangeSum_add (4 ^ 8) (fun t => i0 t + i1 t) i2
    have h1 := rangeSum_add (4 ^ 8) i0 i1
    calc
      rangeSum (4 ^ 8) (fun t => i0 t + i1 t + i2 t + i3 t) =
          rangeSum (4 ^ 8) (fun t => i0 t + i1 t + i2 t) + rangeSum (4 ^ 8) i3 := h3
      _ = rangeSum (4 ^ 8) (fun t => i0 t + i1 t) + rangeSum (4 ^ 8) i2 +
            rangeSum (4 ^ 8) i3 := by rw [h2]
      _ = rangeSum (4 ^ 8) i0 + rangeSum (4 ^ 8) i1 + rangeSum (4 ^ 8) i2 +
            rangeSum (4 ^ 8) i3 := by rw [h1]
  have hi0 : rangeSum (4 ^ 8) i0 = 1 := by
    simpa [i0] using rangeSum_indicator (a := rep 0 8) (rep_lt 0 8 (by decide))
  have hi1 : rangeSum (4 ^ 8) i1 = 1 := by
    simpa [i1] using rangeSum_indicator (a := rep 1 8) (rep_lt 1 8 (by decide))
  have hi2 : rangeSum (4 ^ 8) i2 = 1 := by
    simpa [i2] using rangeSum_indicator (a := rep 2 8) (rep_lt 2 8 (by decide))
  have hi3 : rangeSum (4 ^ 8) i3 = 1 := by
    simpa [i3] using rangeSum_indicator (a := rep 3 8) (rep_lt 3 8 (by decide))
  rw [hcongr, hadd, hi0, hi1, hi2, hi3]

/-- Multiplying by `4 ^ 4` clears the lowest four digits. -/
theorem digit0_mul_pow4 (z : Nat) : digit (4 ^ 4 * z) 0 = 0 := by
  unfold digit
  rw [Nat.pow_zero, Nat.div_one]
  have hpow : 4 ^ 4 = 4 * 4 ^ 3 := Nat.pow_succ' (m := 4) (n := 3)
  rw [hpow, Nat.mul_assoc]
  exact Nat.mul_mod_right 4 (4 ^ 3 * z)

/-- The only multiple `4 ^ 4 * z` with `z < 4 ^ 4` in the raw support is `z = 0`. -/
theorem shift_raw_zero {z : Nat} (_hz : z < 4 ^ 4) (h : raw (4 ^ 4 * z) = 1) : z = 0 := by
  have heq : 4 ^ 4 * z = rep (digit (4 ^ 4 * z) 0) 8 := raw_support h
  have hd : digit (4 ^ 4 * z) 0 = 0 := digit0_mul_pow4 z
  have hrep : 4 ^ 4 * z = rep 0 8 := by simpa [hd] using heq
  have hzero : 4 ^ 4 * z = 0 := by simpa [rep_zero 8] using hrep
  have hpow : 4 ^ 4 ≠ 0 := by decide
  rcases Nat.mul_eq_zero.mp hzero with h4 | hz0
  · exact absurd h4 hpow
  · exact hz0

/-- Identity-cut raw mass on the constant block `x = 0` is `1`. -/
theorem four_marginal_at_zero : rangeSum (4 ^ 4) (fun z => raw (4 ^ 4 * z)) = 1 := by
  have hfun : ∀ z, z < 4 ^ 4 → raw (4 ^ 4 * z) = if z = 0 then 1 else 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · have hraw : raw 0 = 1 := by simpa [rep_zero 8] using raw_rep 0 (by decide)
      rw [hz0, ite_eq_left rfl, Nat.mul_zero, hraw]
    · have hne : raw (4 ^ 4 * z) ≠ 1 := by
        intro hr
        exact hz0 (shift_raw_zero hz hr)
      rw [ite_eq_right hz0]
      exact raw_eq_zero_of_ne_one hne
  have hcongr :=
    rangeSum_congr (n := 4 ^ 4) (f := fun z => raw (4 ^ 4 * z))
      (g := fun z => if z = 0 then 1 else 0) hfun
  have hind := rangeSum_indicator (n := 4 ^ 4) (a := 0) (by decide)
  rw [hcongr]
  exact hind

/--
The normalized diagonal candidate fails the identity four-party cut.

`rangeSum raw = 4` and the constant-block raw mass is `1`. After dividing by the
squared norm factor `4`, the marginal entry is `1 / 4`. The maximally mixed
target is `1 / 256`. Clearing the positive denominator `4 * 256` is exactly
`4 ^ 4 * 1 ≠ 4`.
-/
theorem diagonal_identity_marginal_obstruction :
    rangeSum (4 ^ 8) raw = 4 ∧
      rangeSum (4 ^ 4) (fun z => raw (4 ^ 4 * z)) = 1 ∧
        4 ^ 4 * 1 ≠ 4 := by
  refine ⟨raw_norm, four_marginal_at_zero, ?_⟩
  decide

/-- One-party raw mass of symbol `a` is `1`. -/
theorem one_party_mass (a : Nat) (ha : a < 4) :
    rangeSum (4 ^ 8) (fun t => if digit t 0 = a then raw t else 0) = 1 := by
  have hfun : ∀ t, t < 4 ^ 8 →
      (if digit t 0 = a then raw t else 0) = if t = rep a 8 then 1 else 0 := by
    intro t _
    by_cases ht : t = rep a 8
    · have hd : digit (rep a 8) 0 = a := digit_rep a 8 0 ha (by decide)
      rw [ht, ite_eq_left hd, raw_rep a ha, ite_eq_left rfl]
    · by_cases hd : digit t 0 = a
      · have hraw : raw t = 0 := by
          by_cases hr : raw t = 1
          · have heq : t = rep a 8 := by simpa [hd] using raw_support hr
            exact absurd heq ht
          · exact raw_eq_zero_of_ne_one hr
        rw [ite_eq_left hd, hraw, ite_eq_right ht]
      · rw [ite_eq_right hd, ite_eq_right ht]
  have hcongr :=
    rangeSum_congr (n := 4 ^ 8)
      (f := fun t => if digit t 0 = a then raw t else 0)
      (g := fun t => if t = rep a 8 then 1 else 0) hfun
  rw [hcongr]
  exact rangeSum_indicator (a := rep a 8) (rep_lt a 8 ha)

/--
Every one-party diagonal of the diagonal candidate matches `I / 4`.

The raw mass of each symbol is `1` and the raw norm is `4`, so the cleared
one-party identity `4 * 1 = 4` holds. The four-party obstruction of
`diagonal_identity_marginal_obstruction` therefore does not come from a failure
of normalization or of one-party mixing.
-/
theorem diagonal_one_party_matches (a : Nat) (ha : a < 4) :
    4 * rangeSum (4 ^ 8) (fun t => if digit t 0 = a then raw t else 0) =
      rangeSum (4 ^ 8) raw := by
  rw [one_party_mass a ha, raw_norm]

/-- The zeroth digit of a slot `a + 4 * rest` is `a` when `a < 4`. -/
theorem digit0_slot (a rest : Nat) (ha : a < 4) : digit (a + 4 * rest) 0 = a := by
  unfold digit
  rw [Nat.pow_zero, Nat.div_one, mod_slot a rest ha]

/-- Higher digits of `a + 4 * rest` are the digits of `rest`. -/
theorem digit_rest (a rest k : Nat) (ha : a < 4) :
    digit (a + 4 * rest) (k + 1) = digit rest k := by
  rw [← digit_shift, div_slot a rest ha]

/--
Off-diagonal one-party raw products vanish.

A single environment `rest` cannot complete two different symbols to constant
strings, so each product of raw indicators is `0`.
-/
theorem one_party_off_raw (a b : Nat) (ha : a < 4) (hb : b < 4) (hne : a ≠ b) :
    rangeSum (4 ^ 7) (fun rest => raw (a + 4 * rest) * raw (b + 4 * rest)) = 0 := by
  apply rangeSum_zero
  intro rest _
  rcases raw_dichotomy (a + 4 * rest) with ha0 | ha1
  · rw [ha0, Nat.zero_mul]
  · rcases raw_dichotomy (b + 4 * rest) with hb0 | hb1
    · rw [hb0, Nat.mul_zero]
    · have hda : digit (a + 4 * rest) 0 = a := digit0_slot a rest ha
      have hdb : digit (b + 4 * rest) 0 = b := digit0_slot b rest hb
      have heqa : a + 4 * rest = rep a 8 := by simpa [hda] using raw_support ha1
      have heqb : b + 4 * rest = rep b 8 := by simpa [hdb] using raw_support hb1
      have h1a : digit (a + 4 * rest) 1 = a := by
        rw [heqa]
        exact digit_rep a 8 1 ha (by decide)
      have h1b : digit (b + 4 * rest) 1 = b := by
        rw [heqb]
        exact digit_rep b 8 1 hb (by decide)
      have hra : digit rest 0 = a := by
        rw [← digit_rest a rest 0 ha, h1a]
      have hrb : digit rest 0 = b := by
        rw [← digit_rest b rest 0 hb, h1b]
      exact absurd (hra.symm.trans hrb) hne

/-- The block `x = 1` never meets the constant-string support. -/
theorem nonconstant_block_raw (z : Nat) : raw (1 + 4 ^ 4 * z) = 0 := by
  have hpow : 4 ^ 4 = 4 * 4 ^ 3 := Nat.pow_succ' (m := 4) (n := 3)
  have h0 : digit (1 + 4 ^ 4 * z) 0 = 1 := by
    unfold digit
    rw [Nat.pow_zero, Nat.div_one, hpow, Nat.mul_assoc, Nat.add_comm, Nat.mul_comm]
    exact Nat.mul_add_mod_of_lt (by decide : 1 < 4)
  have h1 : digit (1 + 4 ^ 4 * z) 1 = 0 := by
    unfold digit
    have hdiv : (1 + 4 ^ 4 * z) / 4 = 4 ^ 3 * z := by
      rw [hpow, Nat.mul_assoc]
      exact div_slot 1 (4 ^ 3 * z) (by decide : 1 < 4)
    rw [hdiv]
    have hpow3 : 4 ^ 3 = 4 * 4 ^ 2 := Nat.pow_succ' (m := 4) (n := 2)
    rw [hpow3, Nat.mul_assoc]
    exact Nat.mul_mod_right 4 (4 ^ 2 * z)
  have hne : digit (1 + 4 ^ 4 * z) 1 ≠ digit (1 + 4 ^ 4 * z) 0 := by
    rw [h0, h1]
    decide
  by_cases hr : raw (1 + 4 ^ 4 * z) = 1
  · have hc : const8 (1 + 4 ^ 4 * z) := (raw_cond hr).2
    exact absurd (digits_of_const8 _ 1 hc (by decide)) hne
  · exact raw_eq_zero_of_ne_one hr

/--
The same candidate also fails on a non-constant block, where the raw mass is `0`
rather than the positive wrong weight `1` of the constant block.
-/
theorem diagonal_nonconstant_block_obstruction :
    rangeSum (4 ^ 4) (fun z => raw (1 + 4 ^ 4 * z)) = 0 ∧ 4 ^ 4 * 0 ≠ 4 := by
  refine ⟨?_, by decide⟩
  apply rangeSum_zero
  intro z _
  exact nonconstant_block_raw z

/-- Binomial coefficients by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Factorials, defined here so the count does not depend on a larger library. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/--
`8! = C(8, 4) * 4! * 4!` and `C(8, 4) = 70`.

This is the redundancy between all party permutations and the unordered
four-subsets. It does not by itself identify the two formulations of absolute
maximal entanglement: a permutation may also reorder parties inside each block.
-/
theorem permutation_subset_redundancy :
    fact 8 = binom 8 4 * fact 4 * fact 4 ∧ binom 8 4 = 70 := by
  decide

/--
Integer shadow of tracing `I / 256` down to one party: `4 ^ 3` diagonal copies of
weight `1` total `64`, and `64 * 4 = 256`.
-/
theorem maximally_mixed_partial_count : 4 ^ 3 = 64 ∧ 4 ^ 4 = 256 ∧ 64 * 4 = 256 := by
  decide

/-- The four constant strings are the familiar base-`4` repetitions. -/
theorem rep_values :
    rep 0 8 = 0 ∧ rep 1 8 = 21845 ∧ rep 2 8 = 43690 ∧ rep 3 8 = 65535 := by
  decide

end QuantumInformationStructures.AmeEightQuquarts
