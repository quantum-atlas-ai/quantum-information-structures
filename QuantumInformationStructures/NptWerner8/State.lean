module

public import QuantumInformationStructures.NptWerner8.Data
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The explicit complex Werner density matrix and its negative PT eigenvector.

-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace NptWerner8

/-- The flip of the two eight-dimensional subsystems. -/
def swapOp : Matrix Pair Pair ℂ :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm Label Label)

/-- The exact state in Faisal's Theorem 1. -/
noncomputable def rho : Matrix Pair Pair ℂ :=
  (1 / 1448 : ℝ) • ((23 : ℝ) • (1 : Matrix Pair Pair ℂ) - (3 : ℝ) • swapOp)

/-- Partial transpose on the Bob subsystem. -/
def bobPT (A : Matrix Pair Pair ℂ) : Matrix Pair Pair ℂ :=
  fun r c => A (r.1, c.2) (c.1, r.2)

/-- The unnormalized maximally entangled vector. -/
def diagonalVector : Pair → ℂ := fun x => if x.1 = x.2 then 1 else 0

/-- A matrix entry of the flip connects the two exchanged basis labels. -/
theorem swapOp_apply (r c : Pair) :
    swapOp r c = if (r.2, r.1) = c then 1 else 0 := by
  simp [swapOp, eq_comm, Prod.swap]

/-- The flip is Hermitian and squares to the identity. -/
theorem swap_involution : swapOpᴴ = swapOp ∧ swapOp * swapOp = 1 := by
  constructor
  · rw [swapOp, Matrix.conjTranspose_permMatrix]
    rfl
  · have h : ((Equiv.prodComm Label Label) : Equiv.Perm Pair) *
        (Equiv.prodComm Label Label) = 1 := Equiv.ext fun _ => rfl
    simp only [swapOp, ← Matrix.permMatrix_mul, h, Matrix.permMatrix_one]

/-- The positive definite normalized density operator. -/
theorem rho_posDef : rho.PosDef := by
  let M : Matrix Pair Pair ℂ := 1 - swapOp
  have hM : Mᴴ * M = (2 : ℝ) • M := by
    dsimp [M]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, swap_involution.1,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, swap_involution.2]
    rw [two_smul]
    abel
  have hP : M.PosSemidef := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self M).smul
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hM] at h
    have hscale : (1 / 2 : ℝ) • ((2 : ℝ) • M) = M := by
      rw [smul_smul]
      norm_num
    exact hscale ▸ h
  have hsplit :
      (23 : ℝ) • (1 : Matrix Pair Pair ℂ) - (3 : ℝ) • swapOp =
        (20 : ℝ) • (1 : Matrix Pair Pair ℂ) + (3 : ℝ) • M := by
    ext i j
    simp only [M, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      RCLike.real_smul_eq_coe_mul]
    norm_num
    ring
  unfold rho
  rw [hsplit]
  exact ((Matrix.PosDef.one.smul (show (0 : ℝ) < 20 by norm_num)).add_posSemidef
    (hP.smul (show (0 : ℝ) ≤ 3 by norm_num))).smul (by norm_num)

/-- The trace of the eight-dimensional flip equals eight. -/
theorem swap_trace : swapOp.trace = 8 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, swapOp_apply]
  have h (a b : Label) : ((b,a) : Pair) = (a,b) ↔ a = b := by
    simp [Prod.mk.injEq, eq_comm]
  simp_rw [h]
  simp

/-- The physical normalization is exactly trace one. -/
theorem rho_trace : rho.trace = 1 := by
  rw [rho, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, swap_trace, Fintype.card_prod]
  norm_num [RCLike.real_smul_eq_coe_mul]

/-- Transposing Bob changes the swap term into the unnormalized Bell outer product. -/
theorem rho_pt :
    bobPT rho = (1 / 1448 : ℝ) •
      ((23 : ℝ) • (1 : Matrix Pair Pair ℂ) -
        (3 : ℝ) • Matrix.vecMulVec diagonalVector diagonalVector) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [bobPT, rho, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, swapOp_apply, Prod.mk.injEq, diagonalVector]
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    by_cases h₃ : a = b <;> by_cases h₄ : c = d <;>
    simp_all [eq_comm]

/-- The partial transpose has exact eigenvalue -1/1448 on the Bell vector. -/
theorem rho_negative_eigen :
    (bobPT rho).mulVec diagonalVector = (-1 / 1448 : ℂ) • diagonalVector := by
  rw [rho_pt]
  have hdot : diagonalVector ⬝ᵥ diagonalVector = 8 := by
    have h (a b : Label) :
        diagonalVector (a,b) * diagonalVector (a,b) = (if a = b then 1 else 0) := by
      by_cases he : a = b <;> simp [diagonalVector, he]
    simp only [dotProduct, Fintype.sum_prod_type, h]
    simp
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hdot]
  ext x
  simp [RCLike.real_smul_eq_coe_mul]
  ring

/-- The claimed negative eigenvector is nonzero. -/
theorem diagonalVector_nonzero : diagonalVector ≠ 0 := by
  intro h
  have hc := congrFun h ((0, 0) : Pair)
  norm_num [diagonalVector] at hc

end NptWerner8
