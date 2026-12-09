module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Tensoring the four Choi certificate conditions.

-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace NptWerner8

universe u v

/-- The computational basis of an ordered sequence of n physical copies. -/
abbrev Copies (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => α × Copies α n

instance (α : Type u) [Fintype α] (n : ℕ) : Fintype (Copies α n) := by
  induction n with
  | zero => unfold Copies; infer_instance
  | succ n ih => unfold Copies; infer_instance

abbrev Choi (ι : Type u) (ο : Type v) := Matrix (ι × ο) (ι × ο) ℂ

/-- Transpose the input indices of a Choi matrix. -/
def inputPT {ι ο : Type*} (A : Choi ι ο) : Choi ι ο :=
  fun r c => A (c.1, r.2) (r.1, c.2)

/-- Tensor two Choi matrices, grouping all inputs ahead of all outputs. -/
def tensorChoi {ι ο ι' ο' : Type*} (A : Choi ι ο) (B : Choi ι' ο') :
    Choi (ι × ι') (ο × ο') := fun r c =>
  A (r.1.1, r.2.1) (c.1.1, c.2.1) * B (r.1.2, r.2.2) (c.1.2, c.2.2)

/-- The ordered tensor powers of a Choi matrix. -/
def choiPower {ι ο : Type*} (A : Choi ι ο) : (n : ℕ) → Choi (Copies ι n) (Copies ο n)
  | 0 => fun _ _ => 1
  | n + 1 => tensorChoi A (choiPower A n)

/-- Tensor power of the fixed input vector. -/
def vectorPower {ι : Type*} (z : ι → ℂ) : (n : ℕ) → Copies ι n → ℂ
  | 0 => fun _ => 1
  | n + 1 => fun x => z x.1 * vectorPower z n x.2

/-- The matrix obtained by applying a Choi operator to the fixed input vector on one leg. -/
def contract {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (z : ι → ℂ)
    (r : ι × ο) (p : ο) : ℂ :=
  ∑ i, A r (i, p) * z i

/-- A grouped tensor product of positive semidefinite Choi matrices is PSD. -/
theorem tensorChoi_psd {ι ο ι' ο' : Type*} [Finite ι] [Finite ο] [Finite ι'] [Finite ο']
    {A : Choi ι ο} {B : Choi ι' ο'} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tensorChoi A B).PosSemidef :=
  (hA.kronecker hB).submatrix
    (fun (x : (ι × ι') × (ο × ο')) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))

/-- The partial input transpose commutes with a grouped tensor product. -/
theorem inputPT_tensor {ι ο ι' ο' : Type*} (A : Choi ι ο) (B : Choi ι' ο') :
    inputPT (tensorChoi A B) = tensorChoi (inputPT A) (inputPT B) := rfl

/-- A single contraction of a grouped tensor product separates into two contractions. -/
theorem contract_tensor {ι ο ι' ο' : Type*} [Fintype ι] [Fintype ι']
    (A : Choi ι ο) (B : Choi ι' ο') (z : ι → ℂ) (w : ι' → ℂ)
    (r : (ι × ι') × (ο × ο')) (p : ο × ο') :
    contract (tensorChoi A B) (fun x => z x.1 * w x.2) r p =
      contract A z (r.1.1, r.2.1) p.1 * contract B w (r.1.2, r.2.2) p.2 := by
  rw [contract, contract, contract, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [tensorChoi]
  ring

/-- The fixed-input agreement of the Choi matrices holds for their tensor powers. -/
theorem contract_power_eq {ι ο : Type*} [Fintype ι] (A B : Choi ι ο) (z : ι → ℂ)
    (h : contract A z = contract B z) (n : ℕ) :
    contract (choiPower A n) (vectorPower z n) =
      contract (choiPower B n) (vectorPower z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext r p
    change contract (tensorChoi A (choiPower A n))
      (fun x => z x.1 * vectorPower z n x.2) r p =
      contract (tensorChoi B (choiPower B n))
        (fun x => z x.1 * vectorPower z n x.2) r p
    rw [contract_tensor, contract_tensor, h, ih]

/-- All three positivity conditions propagate to every tensor power. -/
theorem power_psd {ι ο : Type*} [Fintype ι] [Fintype ο] (A B : Choi ι ο)
    (hPlus : (A + B).PosSemidef) (hMinus : (A - B).PosSemidef)
    (hPT : (inputPT B).PosSemidef) (n : ℕ) :
    (choiPower A n + choiPower B n).PosSemidef ∧
      (choiPower A n - choiPower B n).PosSemidef ∧
      (inputPT (choiPower B n)).PosSemidef := by
  induction n with
  | zero =>
    classical
    have h₁ : (choiPower A 0) = 1 := by
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
      simp [choiPower]
    have h₂ : (choiPower B 0) = 1 := by
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
      simp [choiPower]
    have h₃ : inputPT (choiPower B 0) = 1 := by
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
      simp [choiPower, inputPT]
    rw [h₃, h₁, h₂, sub_self]
    exact ⟨Matrix.PosSemidef.one.add Matrix.PosSemidef.one,
      Matrix.PosSemidef.zero, Matrix.PosSemidef.one⟩
  | succ n ih =>
    rcases ih with ⟨ihPlus, ihMinus, ihPT⟩
    let A' := choiPower A n
    let B' := choiPower B n
    have hP :
        tensorChoi A A' + tensorChoi B B' = (1/2 : ℝ) •
          (tensorChoi (A + B) (A' + B') + tensorChoi (A - B) (A' - B')) := by
      ext r c
      simp [tensorChoi, Algebra.smul_def]
      ring
    have hM :
        tensorChoi A A' - tensorChoi B B' = (1/2 : ℝ) •
          (tensorChoi (A + B) (A' - B') + tensorChoi (A - B) (A' + B')) := by
      ext r c
      simp [tensorChoi, Algebra.smul_def]
      ring
    change (tensorChoi A A' + tensorChoi B B').PosSemidef ∧
      (tensorChoi A A' - tensorChoi B B').PosSemidef ∧
      (inputPT (tensorChoi B B')).PosSemidef
    rw [hP, hM, inputPT_tensor]
    refine ⟨((tensorChoi_psd hPlus ihPlus).add (tensorChoi_psd hMinus ihMinus)).smul ?_,
      ((tensorChoi_psd hPlus ihMinus).add (tensorChoi_psd hMinus ihPlus)).smul ?_,
      tensorChoi_psd hPT ihPT⟩ <;> norm_num

end NptWerner8
