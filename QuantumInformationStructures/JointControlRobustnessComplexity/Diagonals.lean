module

public import QuantumInformationStructures.JointControlRobustnessComplexity.Gap
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Integer diagonal realization of the two four-vertex inputs.
-/

@[expose] public section

namespace QuantumInformationStructures.JointControlRobustnessComplexity

/-- The integer row picking out one perturbation coordinate. -/
def basisRow (j i : Fin 4) : ℤ := if i = j then 1 else 0

/-- Rows of the four diagonal coefficient matrices, interleaved in conjugate pairs. -/
def signedRows (g : FourGraph) : List (Fin 4 → ℤ) :=
  pairedPhases (phaseReps g (basisRow 0) (basisRow 1) (basisRow 2) (basisRow 3))

/-- The dimension of the explicitly listed integer input. -/
theorem signedRows_length (g : FourGraph) : (signedRows g).length = 36 := by
  cases g <;> rfl

/-- Evaluate an integer row on the shared real perturbation. -/
noncomputable def evaluateRow (a b c d : ℝ) (u : Fin 4 → ℤ) : ℝ :=
  (u 0 : ℝ)*a + (u 1 : ℝ)*b + (u 2 : ℝ)*c + (u 3 : ℝ)*d

/-- The exact real phases of the joint generator are evaluations of integer rows. -/
theorem signed_rows_evaluate (g : FourGraph) (a b c d : ℝ) :
    (signedRows g).map (evaluateRow a b c d) = pairedPhases (phaseReps g a b c d) := by
  let f := evaluateRow a b c d
  have hfadd (u v : Fin 4 → ℤ) : f (u+v) = f u+f v := by
    simp only [f, evaluateRow, Pi.add_apply, Int.cast_add]
    ring
  have hfsub (u v : Fin 4 → ℤ) : f (u-v) = f u-f v := by
    simp only [f, evaluateRow, Pi.sub_apply, Int.cast_sub]
    ring
  have hfneg (u : Fin 4 → ℤ) : f (-u) = -f u := by
    simp only [f, evaluateRow, Pi.neg_apply, Int.cast_neg]
    ring
  have h (l : List (Fin 4 → ℤ)) : (pairedPhases l).map f = pairedPhases (l.map f) := by
    induction l with
    | nil => rfl
    | cons u us ih =>
      simp only [pairedPhases, List.flatMap_cons, List.map_append, List.map_cons,
        List.map_nil, hfneg] at ih ⊢
      rw [ih]
  change (signedRows g).map f = _
  rw [signedRows, h]
  have h0 : f (basisRow 0) = a := by norm_num [f, evaluateRow, basisRow]
  have h1 : f (basisRow 1) = b := by norm_num [f, evaluateRow, basisRow]
  have h2 : f (basisRow 2) = c := by norm_num [f, evaluateRow, basisRow]
  have h3 : f (basisRow 3) = d := by norm_num [f, evaluateRow, basisRow]
  cases g <;> simp only [phaseReps, List.map_cons, List.map_nil, hfadd, hfsub, h0, h1, h2, h3]

/-- Every physical row uses only integer coefficients of magnitude at most one. -/
theorem signed_row_bound (g : FourGraph) (i : Fin (signedRows g).length) (j : Fin 4) :
    ((signedRows g)[i.val] j).natAbs ≤ 1 := by
  revert i j
  cases g <;> decide

/-- Each coordinate has exactly 12 nonzero coefficients across the 36 rows. -/
theorem signed_row_count (g : FourGraph) (j : Fin 4) :
    ((signedRows g).filter (fun u => u j != 0)).length = 12 := by
  revert j
  cases g <;> decide

/-- The physical coefficient matrix for one coordinate, with zero drift. -/
def drive (g : FourGraph) (j : Fin 4) :
    Matrix (Fin (signedRows g).length) (Fin (signedRows g).length) ℂ :=
  Matrix.diagonal fun i => ((signedRows g)[i.val] j : ℂ)

/-- The diagonal coefficient matrices are Hermitian. -/
theorem drive_hermitian (g : FourGraph) (j : Fin 4) : (drive g j).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  simp

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm satisfies the frozen unit-norm promise. -/
theorem drive_norm (g : FourGraph) (j : Fin 4) : ‖drive g j‖ ≤ 1 := by
  unfold drive
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : (((signedRows g)[i.val] j).natAbs : ℝ) ≤ 1 := by
    exact_mod_cast signed_row_bound g i j
  simpa only [Complex.norm_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using h

/-- Evaluate the normalized trace by exponentiating the weighted sum of the four physical
drives at unit duration and zero drift. -/
theorem fidelity_eq_physical (g : FourGraph) (a b c d : ℝ) :
    fidelity g a b c d =
      ‖Matrix.trace (NormedSpace.exp ((-Complex.I) •
        ((a : ℂ) • drive g 0 + (b : ℂ) • drive g 1 +
          (c : ℂ) • drive g 2 + (d : ℂ) • drive g 3)))‖ / 36 := by
  change traceAmplitude (phaseReps g a b c d) = _
  unfold traceAmplitude
  have phaseAt (n : ℕ) (hn : n < (signedRows g).length)
      (hm : n < (pairedPhases (phaseReps g a b c d)).length) :
      evaluateRow a b c d (signedRows g)[n] =
        (pairedPhases (phaseReps g a b c d))[n] := by
    have h := congrArg (fun l : List ℝ => l[n]?) (signed_rows_evaluate g a b c d)
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hn,
      List.getElem?_eq_getElem hm, Option.map_some, Option.some.injEq] using h
  have scalarIdentity (row : Fin 4 → ℤ) :
      -(evaluateRow a b c d row : ℂ) * Complex.I =
        -Complex.I * ((a : ℂ) * (row 0 : ℂ) + (b : ℂ) * (row 1 : ℂ) +
          (c : ℂ) * (row 2 : ℂ) + (d : ℂ) * (row 3 : ℂ)) := by
    simp only [evaluateRow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  cases g <;>
    apply congrArg (fun M : Matrix (Fin 36) (Fin 36) ℂ =>
      ‖Matrix.trace (NormedSpace.exp M)‖ / 36)
  all_goals
    simp only [generator, drive, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    apply congrArg (fun f : Fin 36 → ℂ => Matrix.diagonal f)
    funext i
    rw [List.get_eq_getElem, ← phaseAt i.val i.isLt i.isLt]
    change _ = -Complex.I * ((a : ℂ) * _ + (b : ℂ) * _ + (c : ℂ) * _ + (d : ℂ) * _)
    exact scalarIdentity _

end QuantumInformationStructures.JointControlRobustnessComplexity
