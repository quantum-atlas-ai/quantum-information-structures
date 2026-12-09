module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.Shor9SingleError

/-!
# Shor9: no low-weight logical operator

This file enumerates the Shor stabilizer group as the image of all
`Fin 8 → ZMod 2` coefficient functions:

`Sset = {∑ g, c g • gens g | c}`.

The generators are linearly independent, so `Sset.card = 256`.  It also builds
the finite set `weightAtMostTwo` consisting of the zero error, the 27
single-qubit X/Z/Y errors, and the 324 two-qubit X/Z/Y combinations on
distinct qubits.

Main theorem: every Pauli vector in `weightAtMostTwo` whose syndrome is zero
lies in `Sset`.  Equivalently, there is no logical Pauli operator of weight at
most two: a weight-≤2 operator is either detected (nonzero syndrome) or is a
stabilizer.

The file also proves the existence of weight-three logical operators:
`logicalX3 = Z0 + Z3 + Z6` is a Z-type logical, and the dual
`logicalZ3 = X0 + X1 + X2` is X on all three qubits of the first block.
(The naive `X0 + X3 + X6` does not commute with the block Z checks.)  Both
have zero syndrome, weight 3, and are outside `Sset`, yielding the
stabilizer/Pauli-weight statement `shor9_distance_three`.

The file does **not** construct the 512-dimensional encoded space and does not
provide a syndrome-measurement circuit or gate-level decoder.  It proves the
code distance in the stabilizer/Pauli-weight sense, not a circuit-level
fault-tolerance theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace Shor9Distance

open PauliSymplectic
open PauliSymplectic.Shor9
open Shor9SingleError

noncomputable def Sset : Finset (PauliVec 9) :=
  (Finset.univ : Finset (Fin 8 → ZMod 2)).image
    (fun c => ∑ g, c g • gens g)

/-- Source contract for `QecReproduction.Shor9Distance.linearCombination_injective` with the stated hypotheses. -/
lemma linearCombination_injective :
    Function.Injective (fun c : Fin 8 → ZMod 2 => ∑ g, c g • gens g) := by
  intro c d h
  have hsum : (∑ g, c g • gens g) = (∑ g, d g • gens g) := h
  have hzero : (∑ g, (c g - d g) • gens g) = 0 := by
    calc
      (∑ g, (c g - d g) • gens g)
          = ∑ g, (c g • gens g - d g • gens g) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [sub_smul]
      _ = (∑ g, c g • gens g) - (∑ g, d g • gens g) := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hsum, sub_self]
  have hcd : ∀ g : Fin 8, c g - d g = 0 :=
    (Fintype.linearIndependent_iff.mp linearIndependent_gens)
      (fun g => c g - d g) hzero
  funext g
  exact sub_eq_zero.mp (hcd g)

/-- Source contract for `QecReproduction.Shor9Distance.Sset_card` with the stated hypotheses. -/
lemma Sset_card : Sset.card = 256 := by
  unfold Sset
  rw [Finset.card_image_of_injective _ linearCombination_injective]
  simp

/-- Source contract for `QecReproduction.Shor9Distance.mem_Sset_iff_InS` with the stated hypotheses. -/
lemma mem_Sset_iff_InS (x : PauliVec 9) : x ∈ Sset ↔ InS x := by
  simp [Sset, InS]

/-- Source contract for `QecReproduction.Shor9Distance.InS_zero` with the stated hypotheses. -/
lemma InS_zero : InS (0 : PauliVec 9) := ⟨0, by simp⟩

/-- Source contract for `QecReproduction.Shor9Distance.InS_gens` with the stated hypotheses. -/
lemma InS_gens (i : Fin 8) : InS (gens i) := by
  refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
  simp

/-- Source contract for `QecReproduction.Shor9Distance.InS_add` with the stated hypotheses. -/
lemma InS_add {x y : PauliVec 9} (hx : InS x) (hy : InS y) : InS (x + y) := by
  rcases hx with ⟨c, rfl⟩
  rcases hy with ⟨d, rfl⟩
  refine ⟨c + d, ?_⟩
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Source contract for `QecReproduction.Shor9Distance.InS_smul` with the stated hypotheses. -/
lemma InS_smul (a : ZMod 2) {x : PauliVec 9} (hx : InS x) : InS (a • x) := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨a • c, ?_⟩
  calc
    (∑ i, (a • c) i • gens i) = ∑ i, a • (c i • gens i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_smul]
    _ = a • ∑ i, c i • gens i := by
      rw [Finset.smul_sum]

/-- Source contract for `QecReproduction.Shor9Distance.mem_S_implies_InS` with the stated hypotheses. -/
lemma mem_S_implies_InS {x : PauliVec 9} (hx : x ∈ S) : InS x := by
  unfold S at hx
  refine Submodule.span_induction (p := fun x _ => InS x) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, rfl⟩
    exact InS_gens i
  · exact InS_zero
  · intro x y hx hy hxI hyI
    exact InS_add hxI hyI
  · intro a x hx hxI
    exact InS_smul a hxI

/-- Source contract for `QecReproduction.Shor9Distance.mem_Sset_of_mem_S` with the stated hypotheses. -/
lemma mem_Sset_of_mem_S {x : PauliVec 9} (hx : x ∈ S) : x ∈ Sset :=
  (mem_Sset_iff_InS x).mpr (mem_S_implies_InS hx)

def oneBody : Finset (PauliVec 9) :=
  ((Finset.univ.image singleX) ∪ (Finset.univ.image singleZ)) ∪
    (Finset.univ.image singleY)

def twoQubitPairs : Finset (Fin 9 × Fin 9) :=
  (Finset.univ.product Finset.univ).filter (fun p => p.1 ≠ p.2)

def twoBody : Finset (PauliVec 9) :=
  ((twoQubitPairs.product (Finset.univ : Finset (Fin 3 × Fin 3))).image
    (fun q =>
      let i := q.1.1
      let j := q.1.2
      let k := q.2.1
      let l := q.2.2
      singleError k i + singleError l j))

def weightAtMostTwo : Finset (PauliVec 9) :=
  insert 0 (oneBody ∪ twoBody)

/-- Source contract for `QecReproduction.Shor9Distance.shor9_no_low_weight_logical` with the stated hypotheses. -/
theorem shor9_no_low_weight_logical :
    ∀ e ∈ weightAtMostTwo, syn e = 0 → e ∈ Sset := by
  intro e he hsyn
  simp [weightAtMostTwo, oneBody, twoBody, twoQubitPairs] at he
  rcases he with rfl | he | he | he | he
  · exact mem_Sset_of_mem_S (Submodule.zero_mem S)
  · rcases he with ⟨i, rfl⟩
    apply mem_Sset_of_mem_S
    have hmem := shor9_single_error_syndrome_coset_unique
      (e := singleX i) (f := 0)
      ((isSingleError_iff _).mpr ⟨some (0, i), rfl⟩)
      (by simp [IsSingleError])
      (by simpa [syn_zero] using hsyn)
    simpa using hmem
  · rcases he with ⟨i, rfl⟩
    apply mem_Sset_of_mem_S
    have hmem := shor9_single_error_syndrome_coset_unique
      (e := singleZ i) (f := 0)
      ((isSingleError_iff _).mpr ⟨some (1, i), rfl⟩)
      (by simp [IsSingleError])
      (by simpa [syn_zero] using hsyn)
    simpa using hmem
  · rcases he with ⟨i, rfl⟩
    apply mem_Sset_of_mem_S
    have hmem := shor9_single_error_syndrome_coset_unique
      (e := singleY i) (f := 0)
      ((isSingleError_iff _).mpr ⟨some (2, i), rfl⟩)
      (by simp [IsSingleError])
      (by simpa [syn_zero] using hsyn)
    simpa using hmem
  · rcases he with ⟨a, b, hab, k, l, rfl⟩
    apply mem_Sset_of_mem_S
    have hs : syn (singleError k a) + syn (singleError l b) = 0 := by
      simpa [syn_add] using hsyn
    have heq : syn (singleError k a) = syn (singleError l b) := by
      have hneg : syn (singleError k a) = -syn (singleError l b) :=
        eq_neg_of_add_eq_zero_left hs
      have hneg' : -syn (singleError l b) = syn (singleError l b) := by
        funext g
        exact ZMod.neg_eq_self_mod_two (syn (singleError l b) g)
      exact hneg.trans hneg'
    have hmem := shor9_single_error_syndrome_coset_unique
      (e := singleError k a) (f := singleError l b)
      ((isSingleError_iff _).mpr ⟨some (k, a), rfl⟩)
      ((isSingleError_iff _).mpr ⟨some (l, b), rfl⟩)
      heq
    simpa using hmem


/-- Pauli support size: the number of qubits on which the X or Z part is
nonzero. -/
def weight (e : PauliVec 9) : Nat :=
  (Finset.univ.filter (fun i : Fin 9 => e.1 i ≠ 0 ∨ e.2 i ≠ 0)).card

/-- Weight-three Z-type logical: one Z in each three-qubit block. -/
def logicalX3 : PauliVec 9 :=
  singleZ 0 + singleZ 3 + singleZ 6

/-- Weight-three X-type dual logical: X on the three qubits of the first
block.  (The naive `X0 + X3 + X6` does not commute with the block Z checks.) -/
def logicalZ3 : PauliVec 9 :=
  singleX 0 + singleX 1 + singleX 2

/-- Source contract for `QecReproduction.Shor9Distance.syn_logicalX3` with the stated hypotheses. -/
theorem syn_logicalX3 : syn logicalX3 = 0 := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.syn_logicalZ3` with the stated hypotheses. -/
theorem syn_logicalZ3 : syn logicalZ3 = 0 := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.logicalX3_not_mem_Sset` with the stated hypotheses. -/
theorem logicalX3_not_mem_Sset : logicalX3 ∉ Sset := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.logicalZ3_not_mem_Sset` with the stated hypotheses. -/
theorem logicalZ3_not_mem_Sset : logicalZ3 ∉ Sset := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.weight_logicalX3` with the stated hypotheses. -/
theorem weight_logicalX3 : weight logicalX3 = 3 := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.weight_logicalZ3` with the stated hypotheses. -/
theorem weight_logicalZ3 : weight logicalZ3 = 3 := by
  decide

/-- Source contract for `QecReproduction.Shor9Distance.omega_logicalX3_logicalZ3` with the stated hypotheses. -/
theorem omega_logicalX3_logicalZ3 : omega logicalX3 logicalZ3 = 1 := by
  decide

def support (e : PauliVec 9) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => e.1 i ≠ 0 ∨ e.2 i ≠ 0)

/-- Source contract for `QecReproduction.Shor9Distance.weight_eq_support_card` with the stated hypotheses. -/
lemma weight_eq_support_card (e : PauliVec 9) : weight e = (support e).card := rfl

/-- Source contract for `QecReproduction.Shor9Distance.mem_support` with the stated hypotheses. -/
lemma mem_support {e : PauliVec 9} {i : Fin 9} :
    i ∈ support e ↔ e.1 i ≠ 0 ∨ e.2 i ≠ 0 := by
  unfold support
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Source contract for `QecReproduction.Shor9Distance.singleX_mem_weightAtMostTwo` with the stated hypotheses. -/
lemma singleX_mem_weightAtMostTwo (i : Fin 9) : singleX i ∈ weightAtMostTwo := by
  simp [weightAtMostTwo, oneBody]
/-- Source contract for `QecReproduction.Shor9Distance.singleZ_mem_weightAtMostTwo` with the stated hypotheses. -/
lemma singleZ_mem_weightAtMostTwo (i : Fin 9) : singleZ i ∈ weightAtMostTwo := by
  simp [weightAtMostTwo, oneBody]
/-- Source contract for `QecReproduction.Shor9Distance.singleY_mem_weightAtMostTwo` with the stated hypotheses. -/
lemma singleY_mem_weightAtMostTwo (i : Fin 9) : singleY i ∈ weightAtMostTwo := by
  simp [weightAtMostTwo, oneBody]

/-- Source contract for `QecReproduction.Shor9Distance.eq_zero_of_support_card_zero` with the stated hypotheses. -/
lemma eq_zero_of_support_card_zero {e : PauliVec 9} (h : (support e).card = 0) : e = 0 := by
  have hsupp : support e = ∅ := Finset.card_eq_zero.mp h
  have hx : e.1 = 0 := by
    funext i
    by_contra hi
    have : i ∈ support e := mem_support.mpr (Or.inl hi)
    rw [hsupp] at this
    simp at this
  have hz : e.2 = 0 := by
    funext i
    by_contra hi
    have : i ∈ support e := mem_support.mpr (Or.inr hi)
    rw [hsupp] at this
    simp at this
  exact Prod.ext hx hz

/-- Source contract for `QecReproduction.Shor9Distance.mem_weightAtMostTwo_of_support_card_one` with the stated hypotheses. -/
lemma mem_weightAtMostTwo_of_support_card_one {e : PauliVec 9}
    (h : (support e).card = 1) : e ∈ weightAtMostTwo := by
  obtain ⟨i, hsupp⟩ := Finset.card_eq_one.mp h
  have hout : ∀ j : Fin 9, j ≠ i → e.1 j = 0 ∧ e.2 j = 0 := by
    intro j hji
    have hj : j ∉ support e := by rw [hsupp]; simp [hji]
    rw [mem_support] at hj
    constructor
    · by_contra hx; exact hj (Or.inl hx)
    · by_contra hz; exact hj (Or.inr hz)
  have hi : i ∈ support e := by rw [hsupp]; simp
  have hni : e.1 i ≠ 0 ∨ e.2 i ≠ 0 := (mem_support.mp hi)
  have hxval : e.1 i = 0 ∨ e.1 i = 1 := by simpa using zmod_eq_zero_or_one (e.1 i)
  have hzval : e.2 i = 0 ∨ e.2 i = 1 := by simpa using zmod_eq_zero_or_one (e.2 i)
  rcases hxval with hx0 | hx1 <;> rcases hzval with hz0 | hz1
  · exfalso
    exact hni.elim (fun hx => hx hx0) (fun hz => hz hz0)
  · have he : e = singleZ i := by
      apply Prod.ext
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleZ] using hx0
        · simpa [singleZ, Pi.single_eq_of_ne hji] using (hout j hji).1
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleZ] using hz1
        · simpa [singleZ, Pi.single_eq_of_ne hji] using (hout j hji).2
    rw [he]
    exact singleZ_mem_weightAtMostTwo i
  · have he : e = singleX i := by
      apply Prod.ext
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleX] using hx1
        · simpa [singleX, Pi.single_eq_of_ne hji] using (hout j hji).1
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleX] using hz0
        · simpa [singleX, Pi.single_eq_of_ne hji] using (hout j hji).2
    rw [he]
    exact singleX_mem_weightAtMostTwo i
  · have he : e = singleY i := by
      apply Prod.ext
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleY, singleX, singleZ] using hx1
        · simpa [singleY, singleX, singleZ, Pi.single_eq_of_ne hji] using (hout j hji).1
      · funext j
        by_cases hji : j = i
        · subst j; simpa [singleY, singleX, singleZ] using hz1
        · simpa [singleY, singleX, singleZ, Pi.single_eq_of_ne hji] using (hout j hji).2
    rw [he]
    exact singleY_mem_weightAtMostTwo i


/-- Source contract for `QecReproduction.Shor9Distance.exists_singleError_at` with the stated hypotheses. -/
lemma exists_singleError_at {i : Fin 9} {x z : ZMod 2}
    (h : x ≠ 0 ∨ z ≠ 0) :
    ∃ k : Fin 3, (singleError k i).1 i = x ∧ (singleError k i).2 i = z := by
  have hx : x = 0 ∨ x = 1 := by simpa using zmod_eq_zero_or_one x
  have hz : z = 0 ∨ z = 1 := by simpa using zmod_eq_zero_or_one z
  rcases hx with hx0 | hx1 <;> rcases hz with hz0 | hz1
  · exact False.elim (h.elim (fun hx => hx hx0) (fun hz => hz hz0))
  · exact ⟨1, by simp [singleError, singleZ, hx0, hz1]⟩
  · exact ⟨0, by simp [singleError, singleX, hx1, hz0]⟩
  · exact ⟨2, by simp [singleError, singleX, singleZ, singleY, hx1, hz1]⟩

/-- Source contract for `QecReproduction.Shor9Distance.mem_weightAtMostTwo_of_support_card_two` with the stated hypotheses. -/
lemma mem_weightAtMostTwo_of_support_card_two {e : PauliVec 9}
    (h : (support e).card = 2) : e ∈ weightAtMostTwo := by
  obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp h
  have hout : ∀ k : Fin 9, k ≠ i → k ≠ j → e.1 k = 0 ∧ e.2 k = 0 := by
    intro k hki hkj
    have hk : k ∉ support e := by
      rw [hsupp]
      simp [hki, hkj]
    rw [mem_support] at hk
    constructor
    · by_contra hx; exact hk (Or.inl hx)
    · by_contra hz; exact hk (Or.inr hz)
  have hi : i ∈ support e := by rw [hsupp]; simp
  have hj : j ∈ support e := by rw [hsupp]; simp [hij]
  have hni : e.1 i ≠ 0 ∨ e.2 i ≠ 0 := mem_support.mp hi
  have hnj : e.1 j ≠ 0 ∨ e.2 j ≠ 0 := mem_support.mp hj
  obtain ⟨ki, hki1, hki2⟩ := exists_singleError_at (i := i) hni
  obtain ⟨kj, hkj1, hkj2⟩ := exists_singleError_at (i := j) hnj
  have he : e = singleError ki i + singleError kj j := by
    fin_cases ki <;> fin_cases kj <;>
    all_goals
      apply Prod.ext
      · funext k
        by_cases hki : k = i
        · subst k
          simp [singleError, singleX, singleZ, singleY, Pi.single_eq_same,
            ← hki1, ← hki2, Pi.single_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst k
            simp [singleError, singleX, singleZ, singleY, Pi.single_eq_same,
              ← hkj1, ← hkj2, Pi.single_eq_of_ne (Ne.symm hij)]
          · have ho := hout k hki hkj
            simp [ho.1, ho.2, singleError, singleX, singleZ, singleY,
              Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      · funext k
        by_cases hki : k = i
        · subst k
          simp [singleError, singleX, singleZ, singleY, Pi.single_eq_same,
            ← hki1, ← hki2, Pi.single_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst k
            simp [singleError, singleX, singleZ, singleY, Pi.single_eq_same,
              ← hkj1, ← hkj2, Pi.single_eq_of_ne (Ne.symm hij)]
          · have ho := hout k hki hkj
            simp [ho.2, ho.1, singleError, singleX, singleZ, singleY,
              Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [he]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨((i, j), (ki, kj)), ?_, rfl⟩
  simp [twoQubitPairs, hij]

/-- Source contract for `QecReproduction.Shor9Distance.mem_weightAtMostTwo_of_support_card_le_two` with the stated hypotheses. -/
lemma mem_weightAtMostTwo_of_support_card_le_two {e : PauliVec 9}
    (h : (support e).card ≤ 2) : e ∈ weightAtMostTwo := by
  have hcases : (support e).card = 0 ∨ (support e).card = 1 ∨ (support e).card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · rw [eq_zero_of_support_card_zero h0]
    simp [weightAtMostTwo]
  · exact mem_weightAtMostTwo_of_support_card_one h1
  · exact mem_weightAtMostTwo_of_support_card_two h2

/-- Source contract for `QecReproduction.Shor9Distance.shor9_distance_three` with the stated hypotheses. -/
theorem shor9_distance_three :
    (∀ e : PauliVec 9, weight e ≤ 2 → syn e = 0 → e ∈ Sset) ∧
      (∃ e : PauliVec 9, syn e = 0 ∧ e ∉ Sset ∧ weight e = 3) := by
  constructor
  · intro e hw hsyn
    exact shor9_no_low_weight_logical e
      (mem_weightAtMostTwo_of_support_card_le_two
        (by simpa [weight_eq_support_card] using hw)) hsyn
  · exact ⟨logicalX3, syn_logicalX3, logicalX3_not_mem_Sset, weight_logicalX3⟩

end Shor9Distance
end QecReproduction
