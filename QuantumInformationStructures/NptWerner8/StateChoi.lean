module

public import QuantumInformationStructures.NptWerner8.GroupedData
public import QuantumInformationStructures.NptWerner8.State
public import QuantumInformationStructures.NptWerner8.Crossed
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Match the scaled Choi output with the actual trace-one Werner state.

-/

set_option autoImplicit false

open Matrix

namespace NptWerner8

/-- The equality indicator is symmetric. -/
theorem delta_comm (a b : Label) : δ a b = δ b a := by simp [δ, eq_comm]

/-- Equality indicators are idempotent. -/
theorem delta_idempotent (a b : Label) : δ a b * δ a b = δ a b := by
  by_cases h : a = b <;> simp [δ, h]

/-- Sum over a single equality constraint, in row-first order. -/
theorem sum_delta (a : Label) (f : Label → ℤ) : (∑ i, δ a i * f i) = f a := by
  simp [δ, ite_mul]

/-- Sum over a single equality constraint, in column-first order. -/
theorem sum_delta' (a : Label) (f : Label → ℤ) : (∑ i, δ i a * f i) = f a := by
  simpa only [delta_comm a] using sum_delta a f

/-- The exact double contraction of the scaled Choi matrix. -/
theorem scaledJ_output (a b c d : Label) :
    (∑ i : Label, ∑ j : Label, scaledJ (word i i a b) (word j j c d)) =
      34040 * (δ a c * δ b d) - 4440 * (δ a d * δ b c) := by
  have hone (x y : Label) : (∑ j : Label, δ x j * δ j y) = δ x y :=
    sum_delta x (fun j => δ j y)
  calc
    _ = ∑ i : Label, ∑ j : Label,
        (3600 * (δ a c * (δ b d * δ i j)) +
          7400 * (δ a c * (δ i b * (δ i j * δ j d))) -
          2160 * (δ b d * (δ i c * (δ a j * δ i j))) -
          4440 * (δ i c * (δ i b * (δ a j * δ j d)))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change 40 * (5 * δ i j * δ a c - 3 * δ i c * δ a j) *
        (18 * δ i j * δ b d + 37 * δ i b * δ j d) = _
      have h := delta_idempotent i j
      linear_combination (3600 * δ a c * δ b d) * h
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs (i : Label) : (∑ j : Label, δ i j) = 1 := by
        simpa only [mul_one] using sum_delta i (fun _ => 1)
      have h₁ (i : Label) : (∑ j : Label, δ a j * δ i j) = δ i a :=
        sum_delta a (fun j => δ i j)
      simp only [hs, hone, h₁, sum_delta' b, sum_delta' c]
      rw [delta_comm c a, delta_comm c b]
      norm_num
      ring

/-- The Choi action produces 40·37·1448 times the physical density matrix. -/
theorem choi_state : applyChoi J diagonalVector diagonalVector = (2143040 : ℂ) • rho := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hz (i : Pair) : star (diagonalVector i) = diagonalVector i := by
    simp [diagonalVector, apply_ite star]
  have he : applyChoi J diagonalVector diagonalVector (a,b) (c,d) =
      ∑ i : Label, ∑ j : Label, (scaledJ (word i i a b) (word j j c d) : ℂ) := by
    simp only [applyChoi, contract, Pi.star_apply, hz, Fintype.sum_prod_type]
    simp only [diagonalVector, J, Matrix.submatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      wordEquiv, Equiv.coe_fn_mk, mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [he]
  have h := congrArg (fun x : ℤ => (x : ℂ)) (scaledJ_output a b c d)
  push_cast at h
  rw [h]
  have hδ (a b c d : Label) : (δ a c : ℂ) * (δ b d : ℂ) =
      if a = c ∧ b = d then 1 else 0 := by
    by_cases h₀ : a = c <;> by_cases h₁ : b = d <;> simp [δ, h₀, h₁]
  have hS : swapOp (a,b) (c,d) = if a = d ∧ b = c then 1 else 0 := by
    simp [swapOp_apply, Prod.mk.injEq, and_comm]
  rw [hδ, hδ]
  simp only [rho, Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul, Matrix.sub_apply,
    Matrix.one_apply, Prod.mk.injEq, hS]
  push_cast
  ring

/-- The physical state on an ordered tensor product of copies. -/
noncomputable def densityPower (n : ℕ) : Matrix (Copies Pair n) (Copies Pair n) ℂ :=
  match n with
  | 0 => fun _ _ => 1
  | n + 1 => fun a b => rho a.1 b.1 * densityPower n a.2 b.2

/-- The Choi action on the fixed input tensor powers gives the actual Werner states. -/
theorem choi_state_power (n : ℕ) :
    applyChoi (choiPower J n) (vectorPower diagonalVector n) (vectorPower diagonalVector n) =
      ((2143040 : ℂ) ^ n) • densityPower n := by
  induction n with
  | zero =>
      ext ⟨⟩ ⟨⟩
      change applyChoi (choiPower J 0) (vectorPower diagonalVector 0) (vectorPower diagonalVector 0)
        PUnit.unit PUnit.unit = (2143040 : ℂ) ^ 0 * 1
      simp [applyChoi, contract, choiPower, vectorPower]
  | succ n ih =>
      ext a b
      change applyChoi (tensorChoi J (choiPower J n))
        (fun x => diagonalVector x.1 * vectorPower diagonalVector n x.2)
        (fun x => diagonalVector x.1 * vectorPower diagonalVector n x.2) a b =
          (2143040 : ℂ) ^ (n + 1) * (rho a.1 b.1 * densityPower n a.2 b.2)
      rw [applyChoi_tensor, choi_state, ih]
      simp only [Matrix.smul_apply, smul_eq_mul, pow_succ]
      ring

end NptWerner8
