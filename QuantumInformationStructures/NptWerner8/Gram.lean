module

public import QuantumInformationStructures.NptWerner8.BlockData
public import QuantumInformationStructures.NptWerner8.FactorTree

@[expose] public section

/-! Kernel checks of the exact representative-block LDLᵀ witnesses.

-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace NptWerner8

/-- The rational upper triangular factor, with unit diagonal. -/
def upper (k : Fin 4) (j : Fin 5) (a b : Fin (blockSize j)) : ℚ :=
  if a = b then 1 else
    if a < b then upperData k.val j.val a.val (b.val - a.val - 1) else 0

/-- The fixed rational weights of the factorization. -/
def pivot (k : Fin 4) (j : Fin 5) (i : Fin (blockSize j)) : ℚ :=
  pivotData k.val j.val i.val

/-- Check all entries by a Boolean scan of the representative block. -/
def gramOK (k : Fin 4) (j : Fin 5) (start : Fin 6) : Bool :=
  ((List.finRange (blockSize j)).filter (fun a => a.val / 7 == start.val)).all fun a =>
    (List.finRange (blockSize j)).all fun b => decide
      ((entries k (referenceWord (positiveAxis k) j a)
        (referenceWord (positiveAxis k) j b) : ℚ) =
          ∑ i : Fin (blockSize j), upper k j i a * (pivot k j i * upper k j i b))

/-- The kernel evaluates the exact LDLᵀ identities of all twenty blocks. -/
theorem gram_checked (k : Fin 4) (j : Fin 5) (start : Fin 6) : gramOK k j start = true := by
  have hk := (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide +kernel) k
  have hj := (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide +kernel) j
  have hs := (show ∀ s : Fin 6, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by
    decide +kernel) start
  rcases hk with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every selected entry is recovered by its exact rational LDLᵀ witness. -/
theorem gram_entry (k : Fin 4) (j : Fin 5) (a b : Fin (blockSize j)) :
    (entries k (referenceWord (positiveAxis k) j a)
      (referenceWord (positiveAxis k) j b) : ℚ) =
      ∑ i : Fin (blockSize j), upper k j i a * (pivot k j i * upper k j i b) := by
  have hj := (show ∀ j : Fin 5, blockSize j ≤ 42 by decide +kernel) j
  have ha := a.isLt
  let s : Fin 6 := ⟨a.val / 7, by omega⟩
  have hm : a ∈ (List.finRange (blockSize j)).filter (fun a => a.val / 7 == s.val) :=
    List.mem_filter.mpr ⟨List.mem_finRange a, by simp [s]⟩
  have h := List.all_eq_true.mp (gram_checked k j s) a hm
  exact of_decide_eq_true (List.all_eq_true.mp h b (List.mem_finRange b))

/-- All exact pivots of the four matrices are nonnegative. -/
theorem pivot_nonneg (k : Fin 4) (j : Fin 5) (i : Fin (blockSize j)) : 0 ≤ pivot k j i := by
  have h : ∀ k : Fin 4, ∀ j : Fin 5, ∀ i : Fin (blockSize j), 0 ≤ pivot k j i := by
    decide +kernel
  exact h k j i

/-- Every pivot of the kernel-corrected matrix is strictly positive. -/
theorem pivot_pos (j : Fin 5) (i : Fin (blockSize j)) : 0 < pivot 3 j i := by
  have h : ∀ j : Fin 5, ∀ i : Fin (blockSize j), 0 < pivot 3 j i := by
    decide +kernel
  exact h j i

end NptWerner8
