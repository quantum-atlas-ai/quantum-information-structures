module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Majority decoder for the classical bit-flip repetition code

For each natural number `t`, the code has length `2*t+1` and codewords are
the constant vectors `0…0` and `1…1`.  The decoder counts the nonzero
positions and outputs the corresponding constant vector.  This file proves
that it corrects every bit-flip error of weight at most `t`.

This is a classical bit-flip repetition-code result.  It is not a quantum
surface-code decoder, a full CSS decoder, a threshold theorem or a
circuit-level noise model.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery

namespace QecReproduction

namespace RepetitionMajority

variable (t : Nat)

/-- A word of length `2*t+1` over `ZMod 2`. -/
abbrev Word := Fin (2 * t + 1) → ZMod 2

/-- The constant binary word. -/
def const (b : ZMod 2) : Word t := fun _ => b

/-- Number of nonzero positions. -/
def ones (r : Word t) : Nat := bitWeight r

/-- Majority vote, using the threshold `t = (2*t+1 - 1) / 2`. -/
def majority (r : Word t) : ZMod 2 :=
  if ones t r ≤ t then 0 else 1

/-- Decode by replacing the received word with the majority constant word. -/
def decode (r : Word t) : Word t := const t (majority t r)

/-- Source contract for `QecReproduction.RepetitionMajority.zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma zmod_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with h0 | h1
  · left
    exact (ZMod.val_eq_zero x).mp h0
  · right
    exact (ZMod.val_eq_one (by norm_num) x).mp h1

/-- Source contract for `QecReproduction.RepetitionMajority.zmod_one_add_ne_zero` with the stated hypotheses. -/
lemma zmod_one_add_ne_zero (x : ZMod 2) : (1 + x ≠ 0) ↔ x = 0 := by
  rcases zmod_eq_zero_or_one x with rfl | rfl
  · simp
  · have h : (1 : ZMod 2) + 1 = 0 := by
      apply ZMod.val_injective 2
      rw [ZMod.val_add]
      simp [ZMod.val_one, ZMod.val_zero]
    simp [h]

/-- Source contract for `QecReproduction.RepetitionMajority.ones_zero_add` with the stated hypotheses. -/
lemma ones_zero_add (e : Word t) : ones t (const t 0 + e) = bitWeight e := by
  have h : const t 0 + e = e := by
    funext i
    simp [const]
  rw [ones, h]

/-- Source contract for `QecReproduction.RepetitionMajority.ones_one_add` with the stated hypotheses. -/
lemma ones_one_add (e : Word t) :
    ones t (const t 1 + e) = (2 * t + 1) - bitWeight e := by
  have hfilter :
      (Finset.univ.filter fun i => (const t 1 + e) i ≠ 0) =
        (Finset.univ.filter fun i => e i = 0) := by
    apply Finset.filter_congr
    intro i _
    simp [const, zmod_one_add_ne_zero]
  rw [ones, bitWeight, hfilter]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * t + 1)))) (p := fun i => e i = 0)
  have hnot : (Finset.univ.filter fun i => ¬ e i = 0).card = bitWeight e := by
    simp [bitWeight]
  have hcard : (Finset.univ : Finset (Fin (2 * t + 1))).card = 2 * t + 1 := by
    simp
  omega

/-- Source contract for `QecReproduction.RepetitionMajority.repetition_majority_zero` with the stated hypotheses. -/
lemma repetition_majority_zero (e : Word t) (hw : bitWeight e ≤ t) :
    decode t (const t 0 + e) = const t 0 := by
  have hone : ones t (const t 0 + e) = bitWeight e := ones_zero_add t e
  have hle : ones t (const t 0 + e) ≤ t := by omega
  unfold decode majority
  simp [hle]

/-- Source contract for `QecReproduction.RepetitionMajority.repetition_majority_one` with the stated hypotheses. -/
lemma repetition_majority_one (e : Word t) (hw : bitWeight e ≤ t) :
    decode t (const t 1 + e) = const t 1 := by
  have hone : ones t (const t 1 + e) = (2 * t + 1) - bitWeight e := ones_one_add t e
  have hgt : t < ones t (const t 1 + e) := by omega
  have hnot : ¬ ones t (const t 1 + e) ≤ t := by omega
  unfold decode majority
  simp [hnot]

/-- Majority decoding corrects all bit-flip errors of weight at most
`(2*t+1-1)/2 = t` for both repetition codewords. -/
theorem repetition_majorityDecoder_corrects (e : Word t)
    (hw : bitWeight e ≤ t) :
    decode t (const t 0 + e) = const t 0 ∧
      decode t (const t 1 + e) = const t 1 :=
  ⟨repetition_majority_zero t e hw, repetition_majority_one t e hw⟩

/-- The explicit `t+1`-flip error: the first `t+1` positions are `1`. -/
def badError (t : Nat) : Word t :=
  fun i => if (i : Nat) < t + 1 then 1 else 0

/-- The explicit error has exactly `t+1` nonzero positions. -/
lemma badError_weight (t : Nat) : bitWeight (badError t) = t + 1 := by
  have hle : t + 1 ≤ 2 * t + 1 := by omega
  have hset :
      (Finset.univ.filter fun i : Fin (2 * t + 1) => badError t i ≠ 0) =
        Finset.image (Fin.castLE hle) (Finset.univ : Finset (Fin (t + 1))) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      badError]
    constructor
    · intro hi
      have hlt : (i : Nat) < t + 1 := by
        by_contra h
        have hzero : (if (i : Nat) < t + 1 then (1 : ZMod 2) else 0) = 0 := by
          simp [h]
        exact hi hzero
      refine ⟨⟨i.val, hlt⟩, ?_⟩
      exact Fin.ext (by simp [Fin.castLE])
    · rintro ⟨j, _hj, rfl⟩
      simp [Fin.castLE, j.isLt]
  rw [bitWeight, hset, Finset.card_image_of_injective _ (Fin.castLE_injective hle)]
  simp

/-- The explicit `t+1`-flip error sends the zero word to the majority `1` word. -/
lemma badError_decodes_to_one (t : Nat) :
    decode t (const t 0 + badError t) = const t 1 := by
  have hweight : bitWeight (badError t) = t + 1 := badError_weight t
  have hone : ones t (const t 0 + badError t) = t + 1 := by
    rw [ones_zero_add, hweight]
  have hnot : ¬ ones t (const t 0 + badError t) ≤ t := by omega
  unfold decode majority
  simp [hnot]

/-- Majority decoding is sharp at weight `t+1`: an explicit error of that
weight is decoded to the opposite codeword.  This does not rule out a
different, optimal decoder correcting weight `t+1`. -/
theorem repetition_majorityDecoder_fails_at_t_add_one (t : Nat) :
    ∃ e : Word t,
      bitWeight e = t + 1 ∧
        decode t (const t 0 + e) = const t 1 ∧
          decode t (const t 0 + e) ≠ const t 0 := by
  refine ⟨badError t, badError_weight t, badError_decodes_to_one t, ?_⟩
  rw [badError_decodes_to_one t]
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp [const] at h0

end RepetitionMajority

end QecReproduction
