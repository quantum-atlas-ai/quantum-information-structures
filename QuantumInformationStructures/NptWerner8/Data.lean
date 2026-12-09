module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! The scaled integer Choi certificate of Faisal, Appendix A.

-/

set_option autoImplicit false

namespace NptWerner8

abbrev Label := Fin 8
abbrev Axis := Fin 4
abbrev Word := Axis → Label
abbrev Pair := Label × Label

/-- One basis word in input-Alice, input-Bob, output-Alice, output-Bob order. -/
def word (a b c d : Label) : Word := ![a, b, c, d]

/-- The indicator of an equality of computational-basis labels. -/
def δ (a b : Label) : ℤ := if a = b then 1 else 0

/-- The lexicographic order of the 24 permutations in Appendix A. -/
def permutationRow : Fin 24 → Axis → Axis :=
  ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1],
    ![0,3,1,2], ![0,3,2,1], ![1,0,2,3], ![1,0,3,2],
    ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0],
    ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0],
    ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1],
    ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

/-- Every listed row is injective on the four axis labels. -/
theorem permutationRow_injective (i : Fin 24) : Function.Injective (permutationRow i) := by
  have h : ∀ i : Fin 24, ∀ a b : Axis, permutationRow i a = permutationRow i b → a = b := by
    decide +kernel
  exact h i

/-- The 24 integer coefficients of 40 times the certificate. -/
def coefficient : Fin 24 → ℤ :=
  ![88, 77, 16, 24, 24, 16, 380, 40, -288, 128, -525, 760,
    -288, -525, 884, -876, 612, -756, 128, 760, -876, 2060, -756, -172]

/-- The row word after swapping one subsystem with the column. -/
def exchange (axis : Axis) (r c : Word) : Word := Function.update r axis (c axis)

/-- A partially transposed permutation diagram. -/
def wired (axis : Axis) (π : Axis → Axis) (r c : Word) : ℤ :=
  if ∀ i : Axis, exchange axis r c i = exchange axis c r (π i) then 1 else 0

/-- 40 times Q with the partial transpose applied on the given axis. -/
def scaledQ (axis : Axis) : Matrix Word Word ℤ :=
  fun r c => ∑ i : Fin 24, coefficient i * wired axis (permutationRow i) r c

/-- 40 times the Choi matrix for the product of the two local maps. -/
def scaledJ : Matrix Word Word ℤ := fun r c =>
  40 * (5 * δ (r 0) (c 0) * δ (r 2) (c 2) - 3 * δ (r 0) (c 2) * δ (r 2) (c 0)) *
    (18 * δ (r 1) (c 1) * δ (r 3) (c 3) + 37 * δ (r 1) (r 3) * δ (c 1) (c 3))

/-- The matrix of the injection u ⊗ I from the 64-dimensional output space. -/
def uTensor : Matrix Word Pair ℤ :=
  fun r c => δ (r 0) (r 1) * δ (r 2) c.1 * δ (r 3) c.2

/-- The integer entries of (u ⊗ I)(u ⊗ I)ᵀ. -/
def correction : Matrix Word Word ℤ := fun r c =>
  δ (r 0) (r 1) * δ (c 0) (c 1) * δ (r 2) (c 2) * δ (r 3) (c 3)

/-- The three certificate matrices and the kernel-corrected difference. -/
def entries (k : Fin 4) : Matrix Word Word ℤ :=
  ![scaledJ + scaledQ 1, scaledJ - scaledQ 1, scaledQ 0, scaledJ - scaledQ 1 + correction] k

/-- The positive axis in the diagonal torus action for each certificate matrix. -/
def positiveAxis (k : Fin 4) : Axis := if k = 2 then 0 else 1

/-- Integer weight of a computational word under the diagonal torus action. -/
def phase (axis : Axis) (w : Word) (x : Label) : ℤ :=
  2 * δ (w axis) x - (δ (w 0) x + δ (w 1) x + δ (w 2) x + δ (w 3) x)

/-- Each 4-tuple is completely specified by its four projections. -/
theorem word_eta (w : Word) : word (w 0) (w 1) (w 2) (w 3) = w := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    exact (show ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide +kernel) i
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Transposing one coordinate exchanges the two words' contributions there. -/
theorem unsigned_exchange (axis : Axis) (r c : Word) (x : Label) :
    (∑ i : Axis, δ (exchange axis r c i) x) =
      (∑ i : Axis, δ (r i) x) - δ (r axis) x + δ (c axis) x := by
  classical
  have hx : ∑ i ∈ Finset.univ.erase axis, δ (exchange axis r c i) x =
      ∑ i ∈ Finset.univ.erase axis, δ (r i) x := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [exchange, (Finset.mem_erase.mp hi).1]
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset Axis)
    (fun i => δ (exchange axis r c i) x) (Finset.mem_univ axis)
  have h₂ := Finset.sum_erase_add (Finset.univ : Finset Axis)
    (fun i => δ (r i) x) (Finset.mem_univ axis)
  rw [hx, show exchange axis r c axis = c axis by simp [exchange]] at h₁
  omega

/-- Every partially transposed diagram preserves the signed weight. -/
theorem wired_support (axis : Axis) (π : Axis → Axis)
    (hπ : Function.Injective π) (r c : Word)
    (h : ∀ i, exchange axis r c i = exchange axis c r (π i)) :
    phase axis r = phase axis c := by
  let e : Equiv.Perm Axis :=
    Equiv.ofBijective π ((Finite.injective_iff_bijective).mp hπ)
  funext x
  have he : (∑ i : Axis, δ (exchange axis r c i) x) =
      ∑ i : Axis, δ (exchange axis c r i) x := by
    calc
      _ = ∑ i : Axis, δ (exchange axis c r (π i)) x := by simp only [h]
      _ = _ := Equiv.sum_comp e (fun i => δ (exchange axis c r i) x)
  rw [unsigned_exchange, unsigned_exchange] at he
  simp only [Fin.sum_univ_four] at he
  unfold phase
  omega

/-- The certificate diagrams have no entries between different weights. -/
theorem scaledQ_support (axis : Axis) (r c : Word) (h : phase axis r ≠ phase axis c) :
    scaledQ axis r c = 0 := by
  unfold scaledQ
  apply Finset.sum_eq_zero
  intro i _
  rw [wired, ite_eq_right (fun hw => h (wired_support axis _ (permutationRow_injective i) r c hw)),
    mul_zero]

/-- Applying an injective relabeling to the same two words preserves each diagram. -/
theorem wired_rename (axis : Axis) (π : Axis → Axis) {f : Label → Label}
    (hf : Function.Injective f) (r c : Word) :
    wired axis π (f ∘ r) (f ∘ c) = wired axis π r c := by
  have hex (u v : Word) (i : Axis) :
      exchange axis (f ∘ u) (f ∘ v) i = f (exchange axis u v i) := by
    by_cases h : i = axis <;> simp [exchange, h]
  simp only [wired, hex, hf.eq_iff]

/-- Every entry is invariant under an injective relabeling of the alphabet. -/
theorem entries_rename (k : Fin 4) {f : Label → Label}
    (hf : Function.Injective f) (r c : Word) :
    entries k (f ∘ r) (f ∘ c) = entries k r c := by
  have hq (axis : Axis) : scaledQ axis (f ∘ r) (f ∘ c) = scaledQ axis r c := by
    simp only [scaledQ, wired_rename _ _ hf]
  have hj : scaledJ (f ∘ r) (f ∘ c) = scaledJ r c := by
    simp only [scaledJ, Function.comp_apply, δ, hf.eq_iff]
  have hc : correction (f ∘ r) (f ∘ c) = correction r c := by
    simp only [correction, Function.comp_apply, δ, hf.eq_iff]
  have hk := (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide +kernel) k
  rcases hk with rfl | rfl | rfl | rfl
  · change scaledJ (f ∘ r) (f ∘ c) + scaledQ 1 (f ∘ r) (f ∘ c) = _
    rw [hj, hq]
    rfl
  · change scaledJ (f ∘ r) (f ∘ c) - scaledQ 1 (f ∘ r) (f ∘ c) = _
    rw [hj, hq]
    rfl
  · exact hq 0
  · change scaledJ (f ∘ r) (f ∘ c) - scaledQ 1 (f ∘ r) (f ∘ c) +
      correction (f ∘ r) (f ∘ c) = _
    rw [hj, hq, hc]
    rfl

/-- A nonzero indicator forces equality of its two labels. -/
theorem eq_of_delta_ne_zero {a b : Label} (h : δ a b ≠ 0) : a = b := by
  by_contra hn
  exact h (ite_eq_right hn)

/-- The local Choi factors preserve the phase with axis 1 positive. -/
theorem scaledJ_support (r c : Word) (h : phase 1 r ≠ phase 1 c) : scaledJ r c = 0 := by
  by_contra hn
  unfold scaledJ at hn
  have ha := (mul_ne_zero_iff.mp hn).1
  have hb := (mul_ne_zero_iff.mp hn).2
  have hal := (mul_ne_zero_iff.mp ha).2
  have hA : (r 0 = c 0 ∧ r 2 = c 2) ∨ (r 0 = c 2 ∧ r 2 = c 0) := by
    by_cases h₁ : 5 * δ (r 0) (c 0) * δ (r 2) (c 2) = 0
    · right
      rw [h₁, zero_sub, neg_ne_zero] at hal
      exact ⟨eq_of_delta_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hal).1).2,
        eq_of_delta_ne_zero (mul_ne_zero_iff.mp hal).2⟩
    · exact Or.inl ⟨eq_of_delta_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h₁).1).2,
        eq_of_delta_ne_zero (mul_ne_zero_iff.mp h₁).2⟩
  have hB : (r 1 = c 1 ∧ r 3 = c 3) ∨ (r 1 = r 3 ∧ c 1 = c 3) := by
    by_cases h₁ : 18 * δ (r 1) (c 1) * δ (r 3) (c 3) = 0
    · right
      rw [h₁, zero_add] at hb
      exact ⟨eq_of_delta_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2,
        eq_of_delta_ne_zero (mul_ne_zero_iff.mp hb).2⟩
    · exact Or.inl ⟨eq_of_delta_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h₁).1).2,
        eq_of_delta_ne_zero (mul_ne_zero_iff.mp h₁).2⟩
  apply h
  funext x
  rcases hA with ⟨ha₀, ha₁⟩ | ⟨ha₀, ha₁⟩ <;>
    rcases hB with ⟨hb₀, hb₁⟩ | ⟨hb₀, hb₁⟩ <;>
    simp only [phase, ha₀, ha₁, hb₀, hb₁] <;> omega

/-- The correction term is supported inside the phase blocks. -/
theorem correction_support (r c : Word) (h : phase 1 r ≠ phase 1 c) :
    correction r c = 0 := by
  by_contra hn
  unfold correction at hn
  have h₁ := (mul_ne_zero_iff.mp hn).1
  have h₂ := (mul_ne_zero_iff.mp h₁).1
  have e₀ := eq_of_delta_ne_zero (mul_ne_zero_iff.mp h₂).1
  have e₁ := eq_of_delta_ne_zero (mul_ne_zero_iff.mp h₂).2
  have e₂ := eq_of_delta_ne_zero (mul_ne_zero_iff.mp h₁).2
  have e₃ := eq_of_delta_ne_zero (mul_ne_zero_iff.mp hn).2
  apply h
  funext x
  simp only [phase, e₀, e₁, e₂, e₃]
  omega

/-- Different signed-weight blocks have zero off-block entries. -/
theorem entries_support (k : Fin 4) (r c : Word)
    (hne : phase (positiveAxis k) r ≠ phase (positiveAxis k) c) :
    entries k r c = 0 := by
  have hk := (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide +kernel) k
  rcases hk with rfl | rfl | rfl | rfl
  · change scaledJ r c + scaledQ 1 r c = 0
    rw [scaledJ_support r c hne, scaledQ_support 1 r c hne, add_zero]
  · change scaledJ r c - scaledQ 1 r c = 0
    rw [scaledJ_support r c hne, scaledQ_support 1 r c hne, sub_zero]
  · exact scaledQ_support _ r c hne
  · change scaledJ r c - scaledQ 1 r c + correction r c = 0
    rw [scaledJ_support r c hne, scaledQ_support 1 r c hne, correction_support r c hne]
    rfl

end NptWerner8
