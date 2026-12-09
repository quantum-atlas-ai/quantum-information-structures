module

/-
# Shor9 syndrome projectors and single-X error states

This file starts the 512-dimensional projector layer on top of the finite
Shor9 syndrome table.  It defines the single-generator plus/minus projectors,
assembles a syndrome projector from the eight stabilizer generators, and
records the remaining proof obligations for the single-X correction theorem.

The model is real, ideal and X-error only.  It does not define a measurement
circuit, Y/Z errors, a decoder circuit, or a threshold.
-/

public import QuantumInformationStructures.QecReproduction.Shor9PauliAction
public import QuantumInformationStructures.QecReproduction.Shor9BlockFactor
public import QuantumInformationStructures.QecReproduction.Shor9Syndrome
public import QuantumInformationStructures.QecReproduction.Shor9SingleError

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace Shor9SyndromeProjection

open Shor9PauliAction
open Shor9EncodedStates
open Shor9Syndrome
open Shor9BlockFactor

/-- The single-generator plus projector, `(I + S_g)/2`. -/
noncomputable def projPlus (g : Fin 8) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  fun i => (1 / 2 : ℝ) * (v i + stabilizerOp g v i)

/-- The single-generator minus projector, `(I - S_g)/2`. -/
noncomputable def projMinus (g : Fin 8) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  fun i => (1 / 2 : ℝ) * (v i - stabilizerOp g v i)

/-- The eight-bit syndrome of a single-qubit X error at `q`.

The first six bits are the support checks from `Shor9Syndrome`; the two
X-type generators have syndrome bit `false`. -/
def XerrorSyndrome (q : Fin 9) : Fin 8 → Bool :=
  fun g =>
    if h : g.val < 6 then
      Shor9Syndrome.XerrorSyndrome q ⟨g.val, h⟩
    else false

/-- Apply the eight single-generator projectors in generator order.  A `true`
syndrome bit selects the minus projector. -/
noncomputable def syndromeProj (s : Fin 8 → Bool) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  (if s 7 then projMinus 7 else projPlus 7)
    ((if s 6 then projMinus 6 else projPlus 6)
      ((if s 5 then projMinus 5 else projPlus 5)
        ((if s 4 then projMinus 4 else projPlus 4)
          ((if s 3 then projMinus 3 else projPlus 3)
            ((if s 2 then projMinus 2 else projPlus 2)
              ((if s 1 then projMinus 1 else projPlus 1)
                ((if s 0 then projMinus 0 else projPlus 0) v)))))))


lemma flipBits3_involutive (i : Fin 8) : flipBits3 (flipBits3 i) = i := by
  fin_cases i <;> rfl

lemma blockX3At_involutive (b : Fin 3) (v : Fin 512 → ℝ) :
    blockX3At b (blockX3At b v) = v := by
  fin_cases b <;> funext i <;>
    simp [blockX3At, blockFlipAt, flipBits3_involutive]

lemma Zop_Zop_comm (q r : Fin 9) (v : Fin 512 → ℝ) :
    Zop q (Zop r v) = Zop r (Zop q v) := by
  funext i
  simp [Zop]
  ring_nf

lemma stabilizerOp_add (g : Fin 8) (v w : Fin 512 → ℝ) :
    stabilizerOp g (v + w) = stabilizerOp g v + stabilizerOp g w := by
  fin_cases g <;> funext i <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      Xop, Zop, blockX3At] <;> ring_nf

lemma stabilizerOp_smul (g : Fin 8) (a : ℝ) (v : Fin 512 → ℝ) :
    stabilizerOp g (fun i => a * v i) = fun i => a * stabilizerOp g v i := by
  fin_cases g <;> funext i <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      Xop, Zop, blockX3At] <;> ring_nf

lemma blockX3At_comm (b c : Fin 3) (v : Fin 512 → ℝ) :
    blockX3At b (blockX3At c v) = blockX3At c (blockX3At b v) := by
  fin_cases b <;> fin_cases c <;> funext i <;>
    simp [blockX3At, blockFlipAt, flipBits3_involutive]

lemma stabilizerOp_involutive (g : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (stabilizerOp g v) = v := by
  fin_cases g <;> funext i <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      Xop_involutive, Zop_involutive, Zop_Zop_comm,
      blockX3At_involutive, blockX3At_comm]

lemma stabilizerOp_projPlus (g : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (projPlus g v) =
      fun i => (1 / 2 : ℝ) * (stabilizerOp g v i + v i) := by
  have h : projPlus g v = fun i => (1 / 2 : ℝ) * (v i + stabilizerOp g v i) := rfl
  rw [h]
  have hsplit : (fun i => (1 / 2 : ℝ) * (v i + stabilizerOp g v i)) =
      (fun i => (1 / 2 : ℝ) * v i) + (fun i => (1 / 2 : ℝ) * stabilizerOp g v i) := by
    funext i
    simp
    ring_nf
  rw [hsplit, stabilizerOp_add, stabilizerOp_smul, stabilizerOp_smul,
    stabilizerOp_involutive]
  funext i
  simp
  ring_nf

lemma stabilizerOp_projMinus (g : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (projMinus g v) =
      fun i => (1 / 2 : ℝ) * (stabilizerOp g v i - v i) := by
  have h : projMinus g v =
      (fun i => (1 / 2 : ℝ) * v i) + (fun i => (-(1 / 2 : ℝ)) * stabilizerOp g v i) := by
    funext i
    simp [projMinus]
    ring_nf
  rw [h, stabilizerOp_add, stabilizerOp_smul, stabilizerOp_smul,
    stabilizerOp_involutive]
  funext i
  simp
  ring_nf

lemma projPlus_idem (g : Fin 8) (v : Fin 512 → ℝ) :
    projPlus g (projPlus g v) = projPlus g v := by
  funext i
  change (1 / 2 : ℝ) * (projPlus g v i + stabilizerOp g (projPlus g v) i) =
    projPlus g v i
  rw [stabilizerOp_projPlus]
  simp [projPlus]
  ring_nf

lemma projMinus_idem (g : Fin 8) (v : Fin 512 → ℝ) :
    projMinus g (projMinus g v) = projMinus g v := by
  funext i
  change (1 / 2 : ℝ) * (projMinus g v i - stabilizerOp g (projMinus g v) i) =
    projMinus g v i
  rw [stabilizerOp_projMinus]
  simp [projMinus]
  ring_nf

lemma projPlus_projMinus (g : Fin 8) (v : Fin 512 → ℝ) :
    projPlus g (projMinus g v) = 0 := by
  funext i
  change (1 / 2 : ℝ) * (projMinus g v i + stabilizerOp g (projMinus g v) i) = 0
  rw [stabilizerOp_projMinus]
  simp [projMinus]
  ring_nf

lemma projPlus_add_projMinus (g : Fin 8) (v : Fin 512 → ℝ) :
    projPlus g v + projMinus g v = v := by
  funext i
  simp [projPlus, projMinus]
  ring_nf

/-! ## Pairwise generator commutation

The eight syndrome generators are pairwise commuting.  This is kept here,
next to the projector layer, so that projector commutation can use it without
an import cycle. -/

/-- A block flip changes the sign of every one-qubit `Z` in that block. -/
lemma zSign3_flipBits3 (q : Fin 3) (i : Fin 8) :
    zSign3 q (flipBits3 i) = - zSign3 q i := by
  fin_cases q <;> fin_cases i <;>
    simp [zSign3, bit3, flipBits3, bits3, idx3, bitVal]

lemma Zop_low_pair_blockX3At_comm (q r : Fin 3) (b : Fin 3)
    (v : Fin 512 → ℝ) :
    Zop (lowQ q) (Zop (lowQ r) (blockX3At b v)) =
      blockX3At b (Zop (lowQ q) (Zop (lowQ r) v)) := by
  fin_cases q <;> fin_cases r <;> fin_cases b <;> funext i <;>
    simp [Zop, blockX3At, blockFlipAt, zSign_low, zSign3_flipBits3,
      idx3, bitVal, Equiv.symm_apply_apply]

lemma Zop_mid_pair_blockX3At_comm (q r : Fin 3) (b : Fin 3)
    (v : Fin 512 → ℝ) :
    Zop (midQ q) (Zop (midQ r) (blockX3At b v)) =
      blockX3At b (Zop (midQ q) (Zop (midQ r) v)) := by
  fin_cases q <;> fin_cases r <;> fin_cases b <;> funext i <;>
    simp [Zop, blockX3At, blockFlipAt, zSign_mid, zSign3_flipBits3,
      idx3, bitVal, Equiv.symm_apply_apply]

lemma Zop_high_pair_blockX3At_comm (q r : Fin 3) (b : Fin 3)
    (v : Fin 512 → ℝ) :
    Zop (highQ q) (Zop (highQ r) (blockX3At b v)) =
      blockX3At b (Zop (highQ q) (Zop (highQ r) v)) := by
  fin_cases q <;> fin_cases r <;> fin_cases b <;> funext i <;>
    simp [Zop, blockX3At, blockFlipAt, zSign_high, zSign3_flipBits3,
      idx3, bitVal, Equiv.symm_apply_apply]

/-- The eight Shor9 syndrome generators commute pairwise. -/
lemma stabilizerOp_comm (g h : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (stabilizerOp h v) = stabilizerOp h (stabilizerOp g v) := by
  fin_cases g <;> fin_cases h <;> funext i <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      Zop_Zop_comm, blockX3At_comm,
      Zop_low_pair_blockX3At_comm, Zop_mid_pair_blockX3At_comm,
      Zop_high_pair_blockX3At_comm]

/-! ## Projector commutation and syndrome idempotence

The projector lemmas below are stronger than the requested `g ≠ h` versions:
they hold for all pairs.  The syndrome idempotence proof composes the eight
projectors through a list lemma, using only single-projector idempotence and
pairwise commutation; it does not enumerate syndrome assignments or coordinates.
-/

/-- Applying a different generator to `projPlus` distributes linearly. -/
lemma stabilizerOp_projPlus_other (g h : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (projPlus h v) =
      fun i => (1 / 2 : ℝ) *
        (stabilizerOp g v i + stabilizerOp g (stabilizerOp h v) i) := by
  have h' : projPlus h v =
      (fun i => (1 / 2 : ℝ) * v i) +
        (fun i => (1 / 2 : ℝ) * stabilizerOp h v i) := by
    funext i
    simp [projPlus]
    ring_nf
  rw [h', stabilizerOp_add, stabilizerOp_smul, stabilizerOp_smul]
  funext i
  simp
  ring_nf

/-- Applying a different generator to `projMinus` distributes linearly. -/
lemma stabilizerOp_projMinus_other (g h : Fin 8) (v : Fin 512 → ℝ) :
    stabilizerOp g (projMinus h v) =
      fun i => (1 / 2 : ℝ) *
        (stabilizerOp g v i - stabilizerOp g (stabilizerOp h v) i) := by
  have h' : projMinus h v =
      (fun i => (1 / 2 : ℝ) * v i) +
        (fun i => (-(1 / 2 : ℝ)) * stabilizerOp h v i) := by
    funext i
    simp [projMinus]
    ring_nf
  rw [h', stabilizerOp_add, stabilizerOp_smul, stabilizerOp_smul]
  funext i
  simp
  ring_nf

lemma projPlus_projPlus_comm (g h : Fin 8) (v : Fin 512 → ℝ) :
    projPlus g (projPlus h v) = projPlus h (projPlus g v) := by
  funext i
  simp [projPlus, stabilizerOp_projPlus_other g h,
    stabilizerOp_projPlus_other h g, stabilizerOp_comm g h]
  ring

lemma projPlus_projMinus_comm (g h : Fin 8) (v : Fin 512 → ℝ) :
    projPlus g (projMinus h v) = projMinus h (projPlus g v) := by
  funext i
  simp [projPlus, projMinus, stabilizerOp_projPlus_other h g,
    stabilizerOp_projMinus_other g h, stabilizerOp_comm g h]
  ring

lemma projMinus_projPlus_comm (g h : Fin 8) (v : Fin 512 → ℝ) :
    projMinus g (projPlus h v) = projPlus h (projMinus g v) := by
  funext i
  simp [projPlus, projMinus, stabilizerOp_projPlus_other g h,
    stabilizerOp_projMinus_other h g, stabilizerOp_comm g h]
  ring

lemma projMinus_projMinus_comm (g h : Fin 8) (v : Fin 512 → ℝ) :
    projMinus g (projMinus h v) = projMinus h (projMinus g v) := by
  funext i
  simp [projMinus, stabilizerOp_projMinus_other g h,
    stabilizerOp_projMinus_other h g, stabilizerOp_comm g h]
  ring

/-- A Boolean syndrome bit selects one of the two projectors for `g`. -/
noncomputable def step (g : Fin 8) (b : Bool) : (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
  if b then projMinus g else projPlus g

lemma step_idem (g : Fin 8) (b : Bool) :
    step g b ∘ step g b = step g b := by
  cases b
  · funext v
    simpa [step] using projPlus_idem g v
  · funext v
    simpa [step] using projMinus_idem g v

lemma step_comm (g h : Fin 8) (b c : Bool) :
    step g b ∘ step h c = step h c ∘ step g b := by
  cases b <;> cases c
  · funext v
    simpa [step] using projPlus_projPlus_comm g h v
  · funext v
    simpa [step] using projPlus_projMinus_comm g h v
  · funext v
    simpa [step] using projMinus_projPlus_comm g h v
  · funext v
    simpa [step] using projMinus_projMinus_comm g h v

/-- Generic composition of a list of endomorphisms. -/
def compList : List ((Fin 512 → ℝ) → (Fin 512 → ℝ)) →
    (Fin 512 → ℝ) → (Fin 512 → ℝ)
  | [] => id
  | f :: fs => f ∘ compList fs

lemma compList_comm (f : (Fin 512 → ℝ) → (Fin 512 → ℝ))
    (fs : List ((Fin 512 → ℝ) → (Fin 512 → ℝ)))
    (h : ∀ g ∈ fs, f ∘ g = g ∘ f) :
    f ∘ compList fs = compList fs ∘ f := by
  induction fs with
  | nil => simp [compList]
  | cons g gs ih =>
      have hg : f ∘ g = g ∘ f := h g (by simp)
      have hgs : ∀ x ∈ gs, f ∘ x = x ∘ f := by
        intro x hx
        exact h x (by simp [hx])
      have ih' := ih hgs
      calc
        f ∘ compList (g :: gs) = f ∘ (g ∘ compList gs) := rfl
        _ = (f ∘ g) ∘ compList gs := by rw [Function.comp_assoc]
        _ = (g ∘ f) ∘ compList gs := by rw [hg]
        _ = g ∘ (f ∘ compList gs) := by rw [Function.comp_assoc]
        _ = g ∘ (compList gs ∘ f) := by rw [ih']
        _ = (g ∘ compList gs) ∘ f := by rw [Function.comp_assoc]
        _ = compList (g :: gs) ∘ f := rfl

lemma compList_idem (fs : List ((Fin 512 → ℝ) → (Fin 512 → ℝ)))
    (hid : ∀ f ∈ fs, f ∘ f = f)
    (hcomm : ∀ f ∈ fs, ∀ g ∈ fs, f ∘ g = g ∘ f) :
    compList fs ∘ compList fs = compList fs := by
  induction fs with
  | nil => simp [compList]
  | cons f fs ih =>
      let T := compList fs
      have hfid : f ∘ f = f := hid f (by simp)
      have hfT : f ∘ T = T ∘ f :=
        compList_comm f fs (fun g hg => hcomm f (by simp) g (by simp [hg]))
      have hTid : T ∘ T = T :=
        ih (fun g hg => hid g (by simp [hg]))
          (fun g hg h hh => hcomm g (by simp [hg]) h (by simp [hh]))
      calc
        compList (f :: fs) ∘ compList (f :: fs) = (f ∘ T) ∘ (f ∘ T) := rfl
        _ = f ∘ (T ∘ (f ∘ T)) := by rw [Function.comp_assoc]
        _ = f ∘ ((T ∘ f) ∘ T) := by rw [Function.comp_assoc]
        _ = f ∘ ((f ∘ T) ∘ T) := by rw [← hfT]
        _ = f ∘ (f ∘ (T ∘ T)) := by rw [Function.comp_assoc]
        _ = f ∘ (f ∘ T) := by rw [hTid]
        _ = (f ∘ f) ∘ T := by rw [Function.comp_assoc]
        _ = f ∘ T := by rw [hfid]
        _ = compList (f :: fs) := rfl

/-- The ordered projector list used by `syndromeProj`. -/
noncomputable def syndromeSteps (s : Fin 8 → Bool) :
    List ((Fin 512 → ℝ) → (Fin 512 → ℝ)) :=
  [step 7 (s 7), step 6 (s 6), step 5 (s 5), step 4 (s 4),
   step 3 (s 3), step 2 (s 2), step 1 (s 1), step 0 (s 0)]

lemma syndromeProj_eq_compList (s : Fin 8 → Bool) :
    syndromeProj s = compList (syndromeSteps s) := rfl

/-- The eight-generator syndrome projection is idempotent. -/
lemma syndromeProj_idem (s : Fin 8 → Bool) (v : Fin 512 → ℝ) :
    syndromeProj s (syndromeProj s v) = syndromeProj s v := by
  rw [syndromeProj_eq_compList]
  have hcomp : compList (syndromeSteps s) ∘ compList (syndromeSteps s) =
      compList (syndromeSteps s) := by
    apply compList_idem
    · intro f hf
      simp only [syndromeSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact step_idem _ _
    · intro f hf g hg
      simp only [syndromeSteps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf hg
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact step_comm _ _ _ _
  exact congrFun hcomp v

/-! ## Orthogonality and completeness of the syndrome projectors -/

noncomputable def syndromeProjPrefix : (n : Nat) → n ≤ 8 → (Fin n → Bool) → (Fin 512 → ℝ) → (Fin 512 → ℝ)
  | 0, _, _ => id
  | n + 1, hn, s =>
      step (Fin.castLE hn (Fin.last n)) (s (Fin.last n)) ∘
        syndromeProjPrefix n (Nat.le_trans (Nat.le_succ n) hn)
          (fun i => s (Fin.castSucc i))

lemma syndromeProjPrefix_succ (n : Nat) (hn : n + 1 ≤ 8) (s : Fin (n+1) → Bool) :
    syndromeProjPrefix (n+1) hn s =
      step (Fin.castLE hn (Fin.last n)) (s (Fin.last n)) ∘
        syndromeProjPrefix n (Nat.le_trans (Nat.le_succ n) hn)
          (fun i => s (Fin.castSucc i)) := rfl

lemma step_comm_prefix (n : Nat) : ∀ (hn : n ≤ 8) (g : Fin 8) (b : Bool) (s : Fin n → Bool),
    step g b ∘ syndromeProjPrefix n hn s =
      syndromeProjPrefix n hn s ∘ step g b := by
  induction n with
  | zero =>
      intro hn g b s
      funext v
      simp [syndromeProjPrefix]
  | succ n ih =>
      intro hn g b s
      have hn' : n ≤ 8 := Nat.le_trans (Nat.le_succ n) hn
      let A : (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
        step (Fin.castLE hn (Fin.last n)) (s (Fin.last n))
      let P : (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
        syndromeProjPrefix n hn' (fun i => s (Fin.castSucc i))
      have hPP : step g b ∘ P = P ∘ step g b :=
        ih hn' g b (fun i => s (Fin.castSucc i))
      calc
        step g b ∘ syndromeProjPrefix (n+1) hn s = step g b ∘ (A ∘ P) := by
          rw [syndromeProjPrefix_succ]
        _ = (step g b ∘ A) ∘ P := by rw [Function.comp_assoc]
        _ = (A ∘ step g b) ∘ P := by rw [← step_comm (Fin.castLE hn (Fin.last n)) g (s (Fin.last n)) b]
        _ = A ∘ (step g b ∘ P) := by rw [Function.comp_assoc]
        _ = A ∘ (P ∘ step g b) := by rw [hPP]
        _ = (A ∘ P) ∘ step g b := by rw [Function.comp_assoc]
        _ = syndromeProjPrefix (n+1) hn s ∘ step g b := by rw [syndromeProjPrefix_succ]

lemma projMinus_projPlus (g : Fin 8) (v : Fin 512 → ℝ) :
    projMinus g (projPlus g v) = 0 := by
  funext i
  change (1 / 2 : ℝ) * (projPlus g v i - stabilizerOp g (projPlus g v) i) = 0
  rw [stabilizerOp_projPlus]
  simp [projPlus]
  ring_nf

lemma step_orthogonal (g : Fin 8) {b c : Bool} (hbc : b ≠ c) :
    step g b ∘ step g c = 0 := by
  cases b <;> cases c
  · contradiction
  · funext v; simpa [step] using projPlus_projMinus g v
  · funext v; simpa [step] using projMinus_projPlus g v
  · contradiction

lemma step_zero (g : Fin 8) (b : Bool) :
    step g b (0 : Fin 512 → ℝ) = 0 := by
  cases b <;> funext i <;> fin_cases g <;>
    simp [step, projPlus, projMinus, stabilizerOp, op0, op1, op2, op3,
      op4, op5, op6, op7, Xop, Zop, blockX3At]

lemma syndromeProjPrefix_orthogonal (n : Nat) :
    ∀ (hn : n ≤ 8) (s t : Fin n → Bool), s ≠ t →
      ∀ v : Fin 512 → ℝ,
        syndromeProjPrefix n hn s (syndromeProjPrefix n hn t v) = 0 := by
  induction n with
  | zero =>
      intro hn s t hne v
      exfalso
      apply hne
      funext i
      exact i.elim0
  | succ n ih =>
      intro hn s t hne v
      have hn' : n ≤ 8 := Nat.le_trans (Nat.le_succ n) hn
      let g : Fin 8 := Fin.castLE hn (Fin.last n)
      let bs : Bool := s (Fin.last n)
      let bt : Bool := t (Fin.last n)
      let S : (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
        syndromeProjPrefix n hn' (fun i => s (Fin.castSucc i))
      let T : (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
        syndromeProjPrefix n hn' (fun i => t (Fin.castSucc i))
      change (step g bs ∘ S) ((step g bt ∘ T) v) = 0
      by_cases hb : bs = bt
      · rw [← hb]
        have htail_ne : (fun i => s (Fin.castSucc i)) ≠
            (fun i => t (Fin.castSucc i)) := by
          intro htail
          apply hne
          rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self t]
          have hinit : Fin.init s = Fin.init t := htail
          rw [hinit]
          exact congrArg (Fin.snoc (Fin.init t)) hb
        have hSorth : S (T v) = 0 :=
          ih hn' (fun i => s (Fin.castSucc i))
            (fun i => t (Fin.castSucc i)) htail_ne v
        have hcommS : step g bs ∘ S = S ∘ step g bs :=
          step_comm_prefix n hn' g bs (fun i => s (Fin.castSucc i))
        calc
          (step g bs ∘ S) ((step g bs ∘ T) v)
              = S (step g bs ((step g bs ∘ T) v)) := by
                simpa [Function.comp_apply] using congrFun hcommS ((step g bs ∘ T) v)
          _ = S (step g bs (T v)) := by
                have hidem : step g bs (step g bs (T v)) = step g bs (T v) := by
                  simpa [Function.comp_apply] using congrFun (step_idem g bs) (T v)
                simp [Function.comp_apply, hidem]
          _ = step g bs (S (T v)) := by
                simpa [Function.comp_apply] using (congrFun hcommS (T v)).symm
          _ = step g bs 0 := by rw [hSorth]
          _ = 0 := step_zero g bs
      · have hcommS : step g bt ∘ S = S ∘ step g bt :=
          step_comm_prefix n hn' g bt (fun i => s (Fin.castSucc i))
        calc
          (step g bs ∘ S) ((step g bt ∘ T) v)
              = step g bs (S (step g bt (T v))) := rfl
          _ = step g bs (step g bt (S (T v))) := by
                have h := congrFun hcommS (T v)
                simpa [Function.comp_apply] using congrArg (step g bs) h.symm
          _ = (step g bs ∘ step g bt) (S (T v)) := rfl
          _ = 0 := by
                simpa [Function.comp_apply] using congrFun (step_orthogonal g hb) (S (T v))

lemma syndromeProj_eq_prefix (s : Fin 8 → Bool) :
    syndromeProj s = syndromeProjPrefix 8 (by decide) s := by
  funext v
  simp [syndromeProj, syndromeProjPrefix, step, Function.comp_apply]

lemma syndromeProj_orthogonal (s t : Fin 8 → Bool) (hne : s ≠ t)
    (v : Fin 512 → ℝ) :
    syndromeProj s (syndromeProj t v) = 0 := by
  rw [syndromeProj_eq_prefix s, syndromeProj_eq_prefix t]
  exact syndromeProjPrefix_orthogonal 8 (by decide) s t hne v

lemma projPlus_add (g : Fin 8) (v w : Fin 512 → ℝ) :
    projPlus g (v + w) = projPlus g v + projPlus g w := by
  funext i
  simp [projPlus, stabilizerOp_add]
  ring

lemma projMinus_add (g : Fin 8) (v w : Fin 512 → ℝ) :
    projMinus g (v + w) = projMinus g v + projMinus g w := by
  funext i
  simp [projMinus, stabilizerOp_add]
  ring

lemma step_add (g : Fin 8) (b : Bool) (v w : Fin 512 → ℝ) :
    step g b (v + w) = step g b v + step g b w := by
  cases b <;> simp [step, projPlus_add, projMinus_add]

lemma step_sum {α : Type*} (g : Fin 8) (b : Bool) (s : Finset α)
    (f : α → Fin 512 → ℝ) :
    step g b (s.sum f) = s.sum (fun a => step g b (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [step_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, step_add, ih]

lemma sum_bool_step (g : Fin 8) (v : Fin 512 → ℝ) :
    (∑ b : Bool, step g b v) = v := by
  simpa [step, add_comm] using projPlus_add_projMinus g v

lemma sum_fin_succ_bool (n : Nat) (f : (Fin (n + 1) → Bool) → Fin 512 → ℝ) :
    (∑ s : Fin (n + 1) → Bool, f s) =
      ∑ b : Bool, ∑ t : Fin n → Bool, f (Fin.snoc t b) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)) f]
  rw [Fintype.sum_prod_type]
  rfl

lemma syndromeProjPrefix_sum (n : Nat) :
    ∀ (hn : n ≤ 8) (v : Fin 512 → ℝ),
      (∑ s : Fin n → Bool, syndromeProjPrefix n hn s v) = v := by
  induction n with
  | zero =>
      intro hn v
      simp [syndromeProjPrefix]
  | succ n ih =>
      intro hn v
      have hn' : n ≤ 8 := Nat.le_trans (Nat.le_succ n) hn
      let g : Fin 8 := Fin.castLE hn (Fin.last n)
      have hterm : ∀ (b : Bool) (t : Fin n → Bool),
          syndromeProjPrefix (n + 1) hn (Fin.snoc t b) v =
            step g b (syndromeProjPrefix n hn' t v) := by
        intro b t
        rw [syndromeProjPrefix_succ]
        simp [g, Fin.snoc_last, Fin.snoc_castSucc]
      calc
        (∑ s : Fin (n + 1) → Bool, syndromeProjPrefix (n + 1) hn s v)
            = ∑ b : Bool, ∑ t : Fin n → Bool,
                step g b (syndromeProjPrefix n hn' t v) := by
              rw [sum_fin_succ_bool]
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro t ht
              exact hterm b t
        _ = ∑ b : Bool, step g b
              (∑ t : Fin n → Bool, syndromeProjPrefix n hn' t v) := by
              apply Finset.sum_congr rfl
              intro b hb
              exact (step_sum g b Finset.univ
                (fun t => syndromeProjPrefix n hn' t v)).symm
        _ = ∑ b : Bool, step g b v := by rw [ih hn' v]
        _ = v := sum_bool_step g v

lemma sum_syndromeProj (v : Fin 512 → ℝ) :
    (Finset.univ.sum fun s : Fin 8 → Bool => syndromeProj s v) = v := by
  simp_rw [syndromeProj_eq_prefix]
  exact syndromeProjPrefix_sum 8 (by decide) v

/-! ## Single-X syndrome membership and correction

This section proves the syndrome eigenvalue of a single-bit X error and the
resulting ideal membership/correction statements. -/

lemma Zop_smul (a : Fin 9) (c : ℝ) (v : Fin 512 → ℝ) :
    Zop a (fun i => c * v i) = fun i => c * Zop a v i := by
  funext i
  simp [Zop]
  ring

lemma Zop_Xop (a q : Fin 9) (v : Fin 512 → ℝ) :
    Zop a (Xop q v) =
      (if a = q then (-1 : ℝ) else 1) • Xop q (Zop a v) := by
  by_cases h : a = q
  · subst a
    funext i
    have hx := congrFun (Xop_Zop_same q v) i
    simp [hx]
  · have h' : q ≠ a := fun hq => h hq.symm
    rw [← Xop_Zop_comm q a h']
    simp [h]

lemma Zop_pair_Xop (a b q : Fin 9) (v : Fin 512 → ℝ) :
    Zop a (Zop b (Xop q v)) =
      (((if a = q then (-1 : ℝ) else 1) *
        (if b = q then (-1 : ℝ) else 1)) • Xop q (Zop a (Zop b v))) := by
  rw [Zop_Xop b q v]
  change Zop a (fun i => (if b = q then (-1 : ℝ) else 1) *
      Xop q (Zop b v) i) =
    fun i => ((if a = q then (-1 : ℝ) else 1) *
      (if b = q then (-1 : ℝ) else 1)) * Xop q (Zop a (Zop b v)) i
  rw [Zop_smul]
  rw [Zop_Xop a q (Zop b v)]
  funext i
  by_cases ha : a = q <;> by_cases hb : b = q <;> simp [ha, hb]



lemma phase_op0 (q : Fin 9) :
    ((if lowQ 0 = q then (-1 : ℝ) else 1) * (if lowQ 1 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 0 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, lowQ]

lemma phase_op1 (q : Fin 9) :
    ((if lowQ 1 = q then (-1 : ℝ) else 1) * (if lowQ 2 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 1 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, lowQ]

lemma phase_op2 (q : Fin 9) :
    ((if midQ 0 = q then (-1 : ℝ) else 1) * (if midQ 1 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 2 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, midQ]

lemma phase_op3 (q : Fin 9) :
    ((if midQ 1 = q then (-1 : ℝ) else 1) * (if midQ 2 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 3 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, midQ]

lemma phase_op4 (q : Fin 9) :
    ((if highQ 0 = q then (-1 : ℝ) else 1) * (if highQ 1 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 4 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, highQ]

lemma phase_op5 (q : Fin 9) :
    ((if highQ 1 = q then (-1 : ℝ) else 1) * (if highQ 2 = q then (-1 : ℝ) else 1)) =
      if XerrorSyndrome q 5 then -1 else 1 := by
  fin_cases q <;>
    simp [XerrorSyndrome, Shor9Syndrome.XerrorSyndrome, Shor9Syndrome.zSupport, highQ]



lemma op0_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op0 (Xop q v) =
      (if XerrorSyndrome q 0 then (-1 : ℝ) else 1) • Xop q (op0 v) := by
  unfold op0
  rw [Zop_pair_Xop, phase_op0]

lemma op1_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op1 (Xop q v) =
      (if XerrorSyndrome q 1 then (-1 : ℝ) else 1) • Xop q (op1 v) := by
  unfold op1
  rw [Zop_pair_Xop, phase_op1]

lemma op2_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op2 (Xop q v) =
      (if XerrorSyndrome q 2 then (-1 : ℝ) else 1) • Xop q (op2 v) := by
  unfold op2
  rw [Zop_pair_Xop, phase_op2]

lemma op3_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op3 (Xop q v) =
      (if XerrorSyndrome q 3 then (-1 : ℝ) else 1) • Xop q (op3 v) := by
  unfold op3
  rw [Zop_pair_Xop, phase_op3]

lemma op4_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op4 (Xop q v) =
      (if XerrorSyndrome q 4 then (-1 : ℝ) else 1) • Xop q (op4 v) := by
  unfold op4
  rw [Zop_pair_Xop, phase_op4]

lemma op5_Xop (q : Fin 9) (v : Fin 512 → ℝ) :
    op5 (Xop q v) =
      (if XerrorSyndrome q 5 then (-1 : ℝ) else 1) • Xop q (op5 v) := by
  unfold op5
  rw [Zop_pair_Xop, phase_op5]

lemma stabilizerOp_z_Xop_eigen (g : Fin 6) (q : Fin 9) (v : Fin 512 → ℝ) :
    stabilizerOp (Fin.castAdd 2 g) (Xop q v) =
      (if XerrorSyndrome q (Fin.castAdd 2 g) then (-1 : ℝ) else 1) •
        Xop q (stabilizerOp (Fin.castAdd 2 g) v) := by
  fin_cases g
  · simpa [stabilizerOp, op0] using op0_Xop q v
  · simpa [stabilizerOp, op1] using op1_Xop q v
  · simpa [stabilizerOp, op2] using op2_Xop q v
  · simpa [stabilizerOp, op3] using op3_Xop q v
  · simpa [stabilizerOp, op4] using op4_Xop q v
  · simpa [stabilizerOp, op5] using op5_Xop q v





lemma blockX3_Xop8_comm (q : Fin 3) (v : Fin 8 → ℝ) :
    blockX3 (Xop8 q v) = Xop8 q (blockX3 v) := by
  fin_cases q <;> funext i <;> fin_cases i <;>
    simp [blockX3, Xop8, flipBits3, flip3, bits3, idx3, bitVal]

lemma blockX3_blockX1_comm (i : Fin 3) (v : Fin 8 → ℝ) :
    blockX3 (blockX1 i v) = blockX1 i (blockX3 v) := by
  fin_cases i <;> funext idx <;> fin_cases idx <;>
    simp [blockX3, blockX1, flipBits3, flip3, bits3, idx3, bitVal]

lemma op6_Xop_shor0 (q : Fin 9) :
    op6 (Xop q shor0) = Xop q shor0 := by
  fin_cases q <;>
    simp [op6, Xop_shor0_factor, posInBlock, lowQ, midQ, highQ,
      blockX3At_tensor0, blockX3At_tensor1, blockX3At_tensor2,
      blockX3_plus, blockX3_blockX1_comm]

lemma op7_Xop_shor0 (q : Fin 9) :
    op7 (Xop q shor0) = Xop q shor0 := by
  fin_cases q <;>
    simp [op7, Xop_shor0_factor, posInBlock, lowQ, midQ, highQ,
      blockX3At_tensor0, blockX3At_tensor1, blockX3At_tensor2,
      blockX3_plus, blockX3_blockX1_comm]



lemma stabilizerOp_z_Xop_shor0 (g : Fin 6) (q : Fin 9) :
    stabilizerOp (Fin.castAdd 2 g) (Xop q shor0) =
      (if XerrorSyndrome q (Fin.castAdd 2 g) then (-1 : ℝ) else 1) •
        Xop q shor0 := by
  rw [stabilizerOp_z_Xop_eigen g q shor0, stabilizerOp_z_shor0]

lemma Xop_stabilizer_eigen_six (g : Fin 8) (hg : g.val < 6) (q : Fin 9) :
    stabilizerOp g (Xop q shor0) =
      (if XerrorSyndrome q g then (-1 : ℝ) else 1) • Xop q shor0 := by
  let g0 : Fin 6 := ⟨g.val, hg⟩
  have hg' : g = Fin.castAdd 2 g0 := by
    ext
    simp [g0, Fin.castAdd]
  rw [hg']
  exact stabilizerOp_z_Xop_shor0 g0 q



lemma stabilizerOp_six_Xop_shor0 (q : Fin 9) :
    stabilizerOp 6 (Xop q shor0) = Xop q shor0 := by
  simpa [stabilizerOp, op6, XerrorSyndrome] using op6_Xop_shor0 q

lemma stabilizerOp_seven_Xop_shor0 (q : Fin 9) :
    stabilizerOp 7 (Xop q shor0) = Xop q shor0 := by
  simpa [stabilizerOp, op7, XerrorSyndrome] using op7_Xop_shor0 q

lemma Xop_stabilizer_eigen (q : Fin 9) (g : Fin 8) :
    stabilizerOp g (Xop q shor0) =
      (if XerrorSyndrome q g then (-1 : ℝ) else 1) • Xop q shor0 := by
  by_cases hg : g.val < 6
  · exact Xop_stabilizer_eigen_six g hg q
  · have hg67 : g = 6 ∨ g = 7 := by
      fin_cases g <;> simp_all
    rcases hg67 with rfl | rfl
    · simpa [stabilizerOp, op6, XerrorSyndrome] using op6_Xop_shor0 q
    · simpa [stabilizerOp, op7, XerrorSyndrome] using op7_Xop_shor0 q



lemma projPlus_fixed_of_eigen (g : Fin 8) (v : Fin 512 → ℝ)
    (h : stabilizerOp g v = v) : projPlus g v = v := by
  funext i
  change (1 / 2 : ℝ) * (v i + stabilizerOp g v i) = v i
  rw [h]
  ring_nf

lemma projMinus_fixed_of_eigen (g : Fin 8) (v : Fin 512 → ℝ)
    (h : stabilizerOp g v = -v) : projMinus g v = v := by
  funext i
  change (1 / 2 : ℝ) * (v i - stabilizerOp g v i) = v i
  rw [h]
  simp
  ring_nf

lemma step_fixed_of_eigen (g : Fin 8) (b : Bool) (v : Fin 512 → ℝ)
    (h : stabilizerOp g v = (if b then (-1 : ℝ) else 1) • v) :
    step g b v = v := by
  cases b
  · have h' : stabilizerOp g v = v := by simpa using h
    simpa [step] using projPlus_fixed_of_eigen g v h'
  · have h' : stabilizerOp g v = -v := by simpa using h
    simpa [step] using projMinus_fixed_of_eigen g v h'

lemma compList_apply_fixed (fs : List ((Fin 512 → ℝ) → (Fin 512 → ℝ)))
    (v : Fin 512 → ℝ) (h : ∀ f ∈ fs, f v = v) :
    compList fs v = v := by
  induction fs with
  | nil => simp [compList]
  | cons f fs ih =>
      simp only [compList, Function.comp_apply]
      rw [ih (fun g hg => h g (by simp [hg]))]
      exact h f (by simp)



lemma Xop_shor0_in_syndrome (q : Fin 9) :
    syndromeProj (XerrorSyndrome q) (Xop q shor0) = Xop q shor0 := by
  rw [syndromeProj_eq_compList]
  apply compList_apply_fixed
  intro f hf
  simp only [syndromeSteps, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact step_fixed_of_eigen _ _ _ (Xop_stabilizer_eigen q _)

theorem single_X_correctable (q : Fin 9) :
    Xop q (syndromeProj (XerrorSyndrome q) (Xop q shor0)) = shor0 := by
  rw [Xop_shor0_in_syndrome]
  exact Xop_involutive q shor0

/-! ## Remaining proof frontier

The finite definitions, generator commutation, projector algebra, syndrome
orthogonality/completeness, X-error syndrome membership and single-X correction
are now verified.  `stabilizerOp_selfAdjoint` is not part of this layer.  No
measurement circuit, decoder, general Y/Z analysis or threshold theorem is
claimed.

They are not hidden behind `sorry`; this file stops at the verified algebra
above.  The unresolved boundary is recorded in `RESULTS-SNAPSHOT.md` and
`EVIDENCE.md`.
-/

end Shor9SyndromeProjection
end QecReproduction
