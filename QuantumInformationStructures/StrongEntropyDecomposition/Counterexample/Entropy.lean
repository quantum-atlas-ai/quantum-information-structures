module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.States

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

/-- Quantum relative entropy for positive definite matrices, using the spectral logarithm. -/
def relative {I : Type*} [Fintype I] [DecidableEq I] (P S : Mat I) : ℝ :=
  (P * (CFC.log P - CFC.log S)).trace.re

def Ffull (t : ℝ) : ℝ := relative rho (sigma t)

def Fad (t : ℝ) : ℝ := relative (partialC (partialB rho)) (partialC (partialB (sigma t)))

def Fcd (t : ℝ) : ℝ := relative (partialA (partialB rho)) (partialA (partialB (sigma t)))

def Fd (t : ℝ) : ℝ :=
  relative (partialAD_A (partialC (partialB rho))) (partialAD_A (partialC (partialB (sigma t))))

def Dabc (t : ℝ) : ℝ := Ffull t - Fd t
def Dab (t : ℝ) : ℝ := Ffull t - Fcd t
def Dbc (t : ℝ) : ℝ := Ffull t - Fad t

def base : ℝ := q * Real.log (2*q) + (1-q) * Real.log (2*(1-q))

/-- Logarithms of the scaled reference blocks agree with the scalar-shift formula. -/
theorem log_refs {K : Type*} [Fintype K] [DecidableEq K] (p : K → Block) {s t : ℝ}
    (hs : 0 < s) (hg : ∀ k, Good (p k) t) :
    CFC.log (refs p s t) = Matrix.blockDiagonal fun k =>
      Real.log s • (1 : Mat Bit) + logSym (p k).a (p k).b (t*(p k).x) := by
  apply cfcLog_blockDiagonal
  · intro k
    exact (sym_hermitian _ _ _).smul (show IsSelfAdjoint s from rfl)
  · intro k
    obtain ⟨ha,hb,hab,hd⟩ := hg k
    exact scaledLog_action hs ha hb hab hd

/-- The first diagonal entry of the matrix log is the first scalar diagonal formula. -/
@[simp] theorem logSym_re00 (a b z : ℝ) : (logSym a b z 0 0).re = log00 a b (z^2) := by
  simp [logSym, log00, sym, Complex.mul_re]
  ring

/-- The second diagonal entry of the matrix log is the second scalar diagonal formula. -/
@[simp] theorem logSym_re11 {a b z : ℝ} (hab : a ≠ b) :
    (logSym a b z 1 1).re = log11 a b (z^2) := by
  let A := eigA a b (z^2)
  let B := eigB a b (z^2)
  let c := dividedLog a b (z^2)
  have hBA : B ≠ A := (eig_identities (z := z) hab).2.2
  have he : Real.log A + c*(B-A) = Real.log B := by
    change Real.log A + (Real.log B - Real.log A)/(B-A) * (B-A) = Real.log B
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hBA)]
    ring
  simp [logSym, log11, sym, Complex.mul_re]
  change Real.log A - c*A + c*b = Real.log B + c*(b-B)
  rw [← he]
  ring

/-- The off-diagonal entry retains the noncommuting block's log multiplier. -/
@[simp] theorem logSym_re01 (a b z : ℝ) :
    (logSym a b z 0 1).re = dividedLog a b (z^2)*z := by
  simp [logSym, sym, Complex.mul_re]

/-- A diagonal input reduces the trace against the reference log to its diagonal entries. -/
theorem relative_diagonal {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (S : Mat I) :
    relative (Matrix.diagonal fun i => (w i : ℂ)) S =
      ∑ i, w i * (Real.log (w i) - (CFC.log S i i).re) := by
  simp [relative, cfcLog_diagonal, Matrix.diagonal_mul, Matrix.trace, Complex.re_sum,
    Complex.mul_re]

/-- The full entropy contribution of each block separates its shared base value and loss. -/
theorem relative_refs {K : Type*} [Fintype K] [DecidableEq K] (p : K → Block) {s t : ℝ}
    (hs : 0 < s) (hg : ∀ k, Good (p k) t) :
    relative (inputs p s) (refs p s t) = ∑ k, 2*s *
      (q*(p k).a * Real.log (2*q) + (1-q)*(p k).b * Real.log (2*(1-q)) + amount (p k) t) := by
  rw [inputs, relative_diagonal, log_refs p hs hg]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨ha,hb,hab,_⟩ := hg k
  have hq : 0 < q := by norm_num [q]
  have hq' : 0 < 1-q := by norm_num [q]
  have hlog (w a : ℝ) (hw : 0 < w) (ha : 0 < a) :
      Real.log (2*s*(w*a)) = Real.log s + Real.log (2*w) + Real.log a := by
    rw [show 2*s*(w*a) = (s*(2*w))*a by ring, Real.log_mul (by positivity) ha.ne',
      Real.log_mul hs.ne' (by positivity)]
  simp [Fin.sum_univ_two, weight, Matrix.blockDiagonal_apply, logSym_re11 hab, amount, blockLoss,
    hlog _ _ hq ha, hlog _ _ hq' hb]
  ring

/-- The conditioning marginal gives the subtracted baseline. -/
theorem Fd_eq (t : ℝ) : Fd t = base := by
  rw [Fd, partialB_rho, partialB_sigma, partialC_inputs, partialC_refs, partialAD_A_inputs,
    partialAD_A_refs, inputD, refD, relative_diagonal, cfcLog_diagonal]
  have hq : q ≠ 0 := by norm_num [q]
  have hq' : 1-q ≠ 0 := by norm_num [q]
  have h (w : ℝ) (hw : w ≠ 0) : Real.log w - Real.log (1/2) = Real.log (2*w) := by
    rw [← Real.log_div hw (by norm_num)]
    congr 1
    ring
  rw [Fin.sum_univ_two]
  change q * (Real.log q - Real.log (1/2)) +
    (1-q) * (Real.log (1-q) - Real.log (1/2)) = base
  rw [h q hq, h (1-q) hq']
  rfl

/-- Subtracting the D marginal from the full four-qubit relative entropy gives G. -/
theorem Dabc_eq {t : ℝ} (ht : |t| ≤ 1/256) : Dabc t = G t := by
  rw [Dabc, Fd_eq, Ffull, rho, sigma,
    relative_refs jointABC (by norm_num) (fun k => joint_good ht k.1 k.2.2)]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, jointABC, joint, G, base]
  ring

/-- The AD and CD relative entropies are equal by the symmetric choice of reference. -/
theorem Fad_Fcd (t : ℝ) : Fad t = Fcd t := by
  rw [Fad, Fcd, partialB_rho, partialB_sigma, partialA_refs, partialC_refs,
    partialA_inputs, partialC_inputs]

/-- Subtraction of the D baseline gives U for the AD marginal. -/
theorem Fad_sub_Fd {t : ℝ} (ht : |t| ≤ 1/256) : Fad t - Fd t = U t := by
  rw [Fd_eq, Fad, partialB_rho, partialB_sigma, partialC_inputs, partialC_refs,
    relative_refs marginal (by norm_num) (marginal_good ht)]
  norm_num [Fin.sum_univ_two, marginal, U, base]
  ring

/-- The numerator in the frozen question is exactly the certified scalar numerator. -/
theorem Dab_add_Dbc_eq {t : ℝ} (ht : |t| ≤ 1/256) : Dab t + Dbc t = N t := by
  have hG := Dabc_eq ht
  have hU := Fad_sub_Fd ht
  rw [Dabc] at hG
  rw [Dab, Dbc, ← Fad_Fcd, N]
  linarith

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
