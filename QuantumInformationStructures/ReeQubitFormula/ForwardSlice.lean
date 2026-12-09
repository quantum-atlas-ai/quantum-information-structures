module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!

# An explicit forward root on one two-qubit REE slice

Girard–Gour–Friedland (arXiv:1402.0034v2, §III.1 and (14), (16)) give the
inverse of the relative-entropy KKT map: if `K = (|φ⟩⟨φ|)ᵀᴮ` is the partial
transpose of the rank-one kernel witness of a full-rank PPT boundary state
`σ`, then `ρ(x) = σ - x L_σ^‡(K)` has closest PPT state `σ` for every
sufficiently small `x > 0`.

On the slice below, `K` is diagonal in an eigenbasis of `σ`, so every
logarithmic divided difference is multiplied by zero and `L_σ^‡(K)` is the
algebraic diagonal matrix `frechetW`. The forward matrix `rho` is written
by its entries first. The root certificate is the identity `rho = sigma - frechetW`,
together with the eigenbasis check that `frechetW` really is that divided
difference, the trace-one and positivity checks, and the partial-transpose
witness `-1/8`.

The same kernel with unequal computational-basis populations
`1/3` and `1/6` makes `[K, σ] ≠ 0`, with commutator entry `√2 / 24`.
The log-free reduction does not apply there. This file does not solve the
general forward map, and it does not remove the logarithms from a
noncommuting preimage.
-/

namespace QuantumInformationStructures.ReeQubitFormula

open Matrix
open scoped Matrix

/-- Positive square root of two, the only irrationality on this slice. -/
noncomputable def s : ℝ := Real.sqrt 2

/-- Square of the positive square root of two. -/
lemma s_mul_self : s * s = 2 := by
  unfold s
  rw [← pow_two]
  exact Real.sq_sqrt (by norm_num)

/-- `s ^ 2 = 2`. -/
@[simp] lemma s_sq : s ^ 2 = 2 := by
  rw [pow_two, s_mul_self]

/-- `s ^ 3 = 2s`. -/
@[simp] lemma s_cube : s ^ 3 = 2 * s := by
  rw [pow_succ, s_sq]

/-- `s` is nonnegative. -/
lemma s_nonneg : 0 ≤ s := by
  unfold s
  exact Real.sqrt_nonneg _

/-- `s` is not zero. -/
lemma s_ne_zero : s ≠ 0 := by
  intro h
  have : s * s = 0 := by simp [h]
  rw [s_mul_self] at this
  norm_num at this

/-- `s` is strictly larger than one. -/
lemma s_gt_one : 1 < s := by
  unfold s
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `s` is strictly smaller than two. -/
lemma s_lt_two : s < 2 := by
  have hsq : s ^ 2 < (2 : ℝ) ^ 2 := by
    rw [s_sq]
    norm_num
  exact (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2

/-- Repeated eigenvalue on the larger block of `sigma`. -/
noncomputable def mu : ℝ := (2 + s) / 8

/-- Repeated eigenvalue on the smaller block of `sigma`. -/
noncomputable def nu : ℝ := (2 - s) / 8

/-- The larger eigenvalue is positive. -/
lemma mu_pos : 0 < mu := by
  unfold mu
  exact div_pos (by linarith [s_nonneg]) (by norm_num)

/-- The smaller eigenvalue is positive. -/
lemma nu_pos : 0 < nu := by
  unfold nu
  exact div_pos (by linarith [s_lt_two]) (by norm_num)

/-- Full-rank two-qubit PPT boundary state, diagonal in the basis below. -/
noncomputable def sigma : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 4, 0, 0, s / 8;
     0, nu, 0, 0;
     0, 0, mu, 0;
     s / 8, 0, 0, 1 / 4]

/-- Divided-difference image of the kernel witness. Off-diagonal logs are absent. -/
noncomputable def frechetW : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1 / 16, 0, 0, -(s / 16);
     0, 1 / 16, 0, 0;
     0, 0, 1 / 16, 0;
     -(s / 16), 0, 0, -1 / 16]

/-- Forward two-qubit state at the explicit root `t = 1`, written by entries. -/
noncomputable def rho : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5 / 16, 0, 0, 3 * s / 16;
     0, (3 - 2 * s) / 16, 0, 0;
     0, 0, (3 + 2 * s) / 16, 0;
     3 * s / 16, 0, 0, 5 / 16]

/-- Orthonormal eigenbasis of `sigma`: columns are the eigenvectors. -/
noncomputable def eigenbasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s / 2, 0, s / 2, 0;
     0, 0, 0, 1;
     0, 1, 0, 0;
     s / 2, 0, -(s / 2), 0]

/-- Partial transpose on the second qubit, computational ordering `a * 2 + b`. -/
def ptB (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M 0 0, M 1 0, M 0 2, M 1 2;
     M 0 1, M 1 1, M 0 3, M 1 3;
     M 2 0, M 3 0, M 2 2, M 3 2;
     M 2 1, M 3 1, M 2 3, M 3 3]

/-- Unnormalized kernel vector of `sigma` partial-transposed, proportional to
`(0, cos(π/8), -sin(π/8), 0)` after clearing the positive scale `sin(π/8)`. -/
noncomputable def kernelCoord : Fin 4 → ℝ :=
  ![0, 1 + s, -1, 0]

/-- Squared Euclidean norm of `kernelCoord`. -/
noncomputable def kernelGram : ℝ :=
  (1 + s) ^ 2 + 1

/-- Rank-one projector onto the normalization of `kernelCoord`. -/
noncomputable def kernelProjector : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => kernelCoord i * kernelCoord j / kernelGram

/-- Partial transpose of that projector. This is the KKT kernel witness `K`. -/
noncomputable def kernelWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -(s / 4);
     0, (2 + s) / 4, 0, 0;
     0, 0, (2 - s) / 4, 0;
     -(s / 4), 0, 0, 0]

/-- Closed form for the squared norm of the kernel vector. -/
lemma kernelGram_eq : kernelGram = 2 * (2 + s) := by
  unfold kernelGram
  ring_nf
  rw [s_sq]
  ring

/-- `2 + s` is nonzero. -/
lemma two_add_s_ne : (2 : ℝ) + s ≠ 0 := by
  linarith [s_nonneg]

/-- `4 + 2s` is nonzero, so the kernel-projector denominators can be cleared. -/
lemma four_add_two_s_ne : (4 : ℝ) + s * 2 ≠ 0 := by
  have h : (4 : ℝ) + s * 2 = 2 * (2 + s) := by ring
  rw [h]
  exact mul_ne_zero (by norm_num) two_add_s_ne

/-- The kernel Gram determinant is nonzero. -/
lemma kernelGram_ne : kernelGram ≠ 0 := by
  rw [kernelGram_eq]
  exact mul_ne_zero (by norm_num) two_add_s_ne

/-- The kernel Gram determinant is positive. -/
lemma kernelGram_pos : 0 < kernelGram := by
  rw [kernelGram_eq]
  have h : 0 < 2 + s := by linarith [s_nonneg]
  positivity

/-- The forward matrix is the inverse image at step `x = 1`. -/
theorem rho_eq_sigma_sub_frechetW : rho = sigma - frechetW := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, sigma, frechetW, mu, nu] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- `sigma` has trace one. -/
theorem trace_sigma : trace sigma = 1 := by
  simp [trace, diag, sigma, mu, nu, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- The forward root has trace one. -/
theorem trace_rho : trace rho = 1 := by
  simp [trace, diag, rho, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- The certified root lies on the commuting stratum. -/
theorem rho_commutes_sigma : rho * sigma = sigma * rho := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, sigma, mu, nu, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- The eigenbasis is a real orthogonal matrix. -/
theorem eigenbasis_orthonormal : eigenbasis.transpose * eigenbasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- `sigma` is diagonal with entries `mu, mu, nu, nu` in `eigenbasis`. -/
theorem eigen_sigma :
    eigenbasis.transpose * sigma * eigenbasis =
      diagonal ![mu, mu, nu, nu] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, sigma, mu, nu, Matrix.mul_apply, Matrix.transpose_apply,
      diagonal, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Diagonal entries of `K` in the eigenbasis of `sigma`. -/
noncomputable def kDiag : Fin 4 → ℝ :=
  ![-(s / 4), (2 - s) / 4, s / 4, (2 + s) / 4]

/-- `kernelWitness` is diagonal in `eigenbasis`. -/
theorem eigen_kernelWitness :
    eigenbasis.transpose * kernelWitness * eigenbasis = diagonal kDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, kernelWitness, kDiag, Matrix.mul_apply, Matrix.transpose_apply,
      diagonal, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- `frechetW` multiplies those diagonal entries by the eigenvalues of `sigma`. -/
theorem eigen_frechetW :
    eigenbasis.transpose * frechetW * eigenbasis =
      diagonal ![mu * kDiag 0, mu * kDiag 1, nu * kDiag 2, nu * kDiag 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, frechetW, kDiag, mu, nu, Matrix.mul_apply, Matrix.transpose_apply,
      diagonal, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Eigenvalues of the forward root, in the same basis. -/
noncomputable def rDiag : Fin 4 → ℝ :=
  ![(5 + 3 * s) / 16, (3 + 2 * s) / 16, (5 - 3 * s) / 16, (3 - 2 * s) / 16]

/-- Eigenvalues of the forward root in `eigenbasis`. -/
theorem eigen_rho :
    eigenbasis.transpose * rho * eigenbasis = diagonal rDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenbasis, rho, rDiag, Matrix.mul_apply, Matrix.transpose_apply,
      diagonal, Fin.sum_univ_four] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- `3 - 2s` is positive. -/
lemma three_sub_two_s_pos : 0 < 3 - 2 * s := by
  have hsq : (s - 1) ^ 2 = 3 - 2 * s := by
    ring_nf
    rw [s_sq]
    ring
  have hpos : 0 < (s - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr s_gt_one)
  simpa [hsq] using hpos

/-- `5 - 3s` is positive. -/
lemma five_sub_three_s_pos : 0 < 5 - 3 * s := by
  have hden : 0 < 5 + 3 * s := by linarith [s_nonneg]
  have hmul : (5 - 3 * s) * (5 + 3 * s) = 7 := by
    ring_nf
    rw [s_sq]
    ring
  have hrewrite : 5 - 3 * s = 7 / (5 + 3 * s) := by
    rw [eq_div_iff (ne_of_gt hden)]
    exact hmul
  rw [hrewrite]
  exact div_pos (by norm_num) hden

/-- Every eigenvalue of the forward root is positive. -/
theorem rDiag_pos : ∀ i, 0 < rDiag i := by
  intro i
  fin_cases i
  · have hnum : (0 : ℝ) < 5 + 3 * s := by linarith [s_nonneg]
    have hden : (0 : ℝ) < 16 := by norm_num
    simpa [rDiag] using div_pos hnum hden
  · have hnum : (0 : ℝ) < 3 + 2 * s := by linarith [s_nonneg]
    have hden : (0 : ℝ) < 16 := by norm_num
    simpa [rDiag] using div_pos hnum hden
  · have hden : (0 : ℝ) < 16 := by norm_num
    simpa [rDiag] using div_pos five_sub_three_s_pos hden
  · have hden : (0 : ℝ) < 16 := by norm_num
    simpa [rDiag] using div_pos three_sub_two_s_pos hden

/-- `t = 1` sits strictly before the first eigenvalue of `rho(t)` hits zero. -/
theorem one_lt_psd_endpoint : (1 : ℝ) < 4 - 2 * s := by
  have hsq : s ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [s_sq]
    norm_num
  have hs : s < 3 / 2 := (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
  linarith

/-- The two nonzero coordinates reproduce `kernelGram`. -/
lemma gram_coord : kernelCoord 1 * kernelCoord 1 + kernelCoord 2 * kernelCoord 2 = kernelGram := by
  simp [kernelCoord, kernelGram]
  ring_nf

/-- Partial-transpose witness on the forward root: the raw quadratic form. -/
theorem rho_pt_quadratic :
    kernelCoord ⬝ᵥ ((ptB rho) *ᵥ kernelCoord) = -(2 + s) / 4 := by
  simp [dotProduct, Matrix.mulVec_apply, ptB, rho, kernelCoord, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- The kernel vector is a null vector of `sigma` partial-transposed. -/
theorem sigma_pt_quadratic :
    kernelCoord ⬝ᵥ ((ptB sigma) *ᵥ kernelCoord) = 0 := by
  simp [dotProduct, Matrix.mulVec_apply, ptB, sigma, mu, nu, kernelCoord, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Normalized partial-transpose expectation of the forward root is `-1/8`. -/
theorem kernel_witness_ratio :
    kernelCoord ⬝ᵥ ((ptB rho) *ᵥ kernelCoord) =
      (-1 / 8) * (kernelCoord ⬝ᵥ kernelCoord) := by
  rw [rho_pt_quadratic]
  simp [dotProduct, kernelCoord, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Partial transpose of the kernel projector is `kernelWitness`. -/
theorem kernelProjector_pt_eq_witness : ptB kernelProjector = kernelWitness := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptB, kernelProjector, kernelWitness, kernelCoord, kernelGram_eq] <;>
    ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals ring_nf
  all_goals (repeat rw [s_sq])
  all_goals (repeat rw [s_mul_self])
  all_goals ring1

/-- Same kernel, with unequal populations on `|00⟩` and `|11⟩`. -/
noncomputable def sigmaDeformed : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 3, 0, 0, s / 8;
     0, nu, 0, 0;
     0, 0, mu, 0;
     s / 8, 0, 0, 1 / 6]

/-- The deformed boundary matrix has trace one. -/
theorem trace_sigmaDeformed : trace sigmaDeformed = 1 := by
  simp [trace, diag, sigmaDeformed, mu, nu, Fin.sum_univ_four]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Corner block determinant of the deformed state is `7/288`. -/
theorem deformed_corner_det :
    (1 / 3 : ℝ) * (1 / 6) - (s / 8) * (s / 8) = 7 / 288 := by
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- Both middle diagonal entries of the deformed state are positive. -/
theorem deformed_middle_pos : 0 < nu ∧ 0 < mu := ⟨nu_pos, mu_pos⟩

/-- Partial-transpose middle block of the deformed state is singular. -/
theorem deformed_gamma_block_det :
    nu * mu - (s / 8) * (s / 8) = 0 := by
  simp [nu, mu]
  ring_nf
  all_goals (try rw [s_sq])
  all_goals (try rw [s_cube])
  all_goals (try rw [s_mul_self])
  all_goals norm_num
  all_goals (field_simp [s_ne_zero, two_add_s_ne, four_add_two_s_ne])
  all_goals (try rw [s_sq])
  all_goals ring1

/-- The log-free eigenbasis reduction fails: the `(0,3)` commutator entry is `√2 / 24`. -/
theorem deformed_commutator_entry :
    (kernelWitness * sigmaDeformed) 0 3 - (sigmaDeformed * kernelWitness) 0 3 = s / 24 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, kernelWitness, sigmaDeformed, mu, nu]
  field_simp
  ring1

/-- The deformed state does not commute with the kernel witness. -/
theorem deformed_commutator_ne_zero :
    kernelWitness * sigmaDeformed ≠ sigmaDeformed * kernelWitness := by
  intro h
  have heq := congr_fun (congr_fun h 0) 3
  have hdiff := deformed_commutator_entry
  rw [heq, sub_self] at hdiff
  exact (div_ne_zero s_ne_zero (by norm_num)) hdiff.symm

end QuantumInformationStructures.ReeQubitFormula
