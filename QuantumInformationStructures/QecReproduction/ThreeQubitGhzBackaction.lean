module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Three-qubit GHZ measurement toy

Basis order is `000,001,010,011,100,101,110,111` (the first qubit is the
most significant bit).  The unnormalized GHZ state is
`ghz = |000> + |111>`, with squared norm 2.  This file checks:

* the three stabilizers `Z1 Z2`, `Z2 Z3`, and `X X X`;
* deterministic Born weights for the corresponding projections;
* the single-qubit `X1` measurement weights and the post-measurement
  `Z1 Z2`/`Z2 Z3` correlations.

It is a real-amplitude, noise-free toy.  It is not a general quantum-measurement
formalization, dynamic stabilizer group, decoder, or threshold result.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction

namespace ThreeQubitGhzBackaction

abbrev GhzVec := Fin 8 → ℝ
abbrev GhzMat := Matrix (Fin 8) (Fin 8) ℝ

/-- Unnormalized GHZ state `|000> + |111>`. -/
def ghz : GhzVec := ![1, 0, 0, 0, 0, 0, 0, 1]

/-- Eigenvalues of `Z1 Z2`, in the basis order above. -/
def zziDiag : Fin 8 → ℝ := ![1, 1, -1, -1, -1, -1, 1, 1]

/-- Eigenvalues of `Z2 Z3`. -/
def izzDiag : Fin 8 → ℝ := ![1, -1, -1, 1, 1, -1, -1, 1]

/-- `Z1 Z2`. -/
def ZZI : GhzMat := Matrix.diagonal zziDiag

/-- `Z2 Z3`. -/
def IZZ : GhzMat := Matrix.diagonal izzDiag

/-- `X X X`; it swaps `000` and `111`, etc. -/
def XXX : GhzMat :=
  !![0,0,0,0,0,0,0,1;
     0,0,0,0,0,0,1,0;
     0,0,0,0,0,1,0,0;
     0,0,0,0,1,0,0,0;
     0,0,0,1,0,0,0,0;
     0,0,1,0,0,0,0,0;
     0,1,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0]

/-- `X1` flips the first qubit. -/
def X1 : GhzMat :=
  !![0,0,0,1,0,0,0,0;
     0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1;
     0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0;
     0,0,0,0,1,0,0,0]

noncomputable def projPlus (A : GhzMat) : GhzMat :=
  (1 / 2 : ℝ) • (1 + A)

noncomputable def projMinus (A : GhzMat) : GhzMat :=
  (1 / 2 : ℝ) • (1 - A)

/-- Real inner product on the eight basis coefficients. -/
def qinner (ψ φ : GhzVec) : ℝ :=
  ψ 0 * φ 0 + ψ 1 * φ 1 + ψ 2 * φ 2 + ψ 3 * φ 3 +
  ψ 4 * φ 4 + ψ 5 * φ 5 + ψ 6 * φ 6 + ψ 7 * φ 7

/-- Unnormalized Born weight `⟪ψ, M ψ⟫`. -/
def bornWeight (ψ : GhzVec) (M : GhzMat) : ℝ :=
  qinner ψ (M.mulVec ψ)

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_mulVec_ghz` with the stated hypotheses. -/
lemma ZZI_mulVec_ghz : ZZI.mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [ZZI, zziDiag, ghz, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_mulVec_ghz` with the stated hypotheses. -/
lemma IZZ_mulVec_ghz : IZZ.mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [IZZ, izzDiag, ghz, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.XXX_mulVec_ghz` with the stated hypotheses. -/
lemma XXX_mulVec_ghz : XXX.mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [XXX, ghz, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.X1_mulVec_ghz` with the stated hypotheses. -/
lemma X1_mulVec_ghz : X1.mulVec ghz = ![0,0,0,1,1,0,0,0] := by
  ext i
  fin_cases i <;> simp [X1, ghz, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_plus_mulVec_ghz` with the stated hypotheses. -/
lemma ZZI_plus_mulVec_ghz : (projPlus ZZI).mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [projPlus, ZZI, zziDiag, Matrix.diagonal_apply, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_plus_mulVec_ghz` with the stated hypotheses. -/
lemma IZZ_plus_mulVec_ghz : (projPlus IZZ).mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [projPlus, IZZ, izzDiag, Matrix.diagonal_apply, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.XXX_plus_mulVec_ghz` with the stated hypotheses. -/
lemma XXX_plus_mulVec_ghz : (projPlus XXX).mulVec ghz = ghz := by
  ext i
  fin_cases i <;> simp [projPlus, XXX, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_minus_mulVec_ghz` with the stated hypotheses. -/
lemma ZZI_minus_mulVec_ghz : (projMinus ZZI).mulVec ghz = 0 := by
  ext i
  fin_cases i <;> simp [projMinus, ZZI, zziDiag, Matrix.diagonal_apply, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_minus_mulVec_ghz` with the stated hypotheses. -/
lemma IZZ_minus_mulVec_ghz : (projMinus IZZ).mulVec ghz = 0 := by
  ext i
  fin_cases i <;> simp [projMinus, IZZ, izzDiag, Matrix.diagonal_apply, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.XXX_minus_mulVec_ghz` with the stated hypotheses. -/
lemma XXX_minus_mulVec_ghz : (projMinus XXX).mulVec ghz = 0 := by
  ext i
  fin_cases i <;> simp [projMinus, XXX, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ghz_norm_sq` with the stated hypotheses. -/
lemma ghz_norm_sq : qinner ghz ghz = 2 := by
  simp [qinner, ghz]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_plus_weight` with the stated hypotheses. -/
lemma ZZI_plus_weight : bornWeight ghz (projPlus ZZI) = 2 := by
  rw [bornWeight, ZZI_plus_mulVec_ghz, ghz_norm_sq]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_plus_weight` with the stated hypotheses. -/
lemma IZZ_plus_weight : bornWeight ghz (projPlus IZZ) = 2 := by
  rw [bornWeight, IZZ_plus_mulVec_ghz, ghz_norm_sq]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.XXX_plus_weight` with the stated hypotheses. -/
lemma XXX_plus_weight : bornWeight ghz (projPlus XXX) = 2 := by
  rw [bornWeight, XXX_plus_mulVec_ghz, ghz_norm_sq]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_minus_weight` with the stated hypotheses. -/
lemma ZZI_minus_weight : bornWeight ghz (projMinus ZZI) = 0 := by
  rw [bornWeight, ZZI_minus_mulVec_ghz]
  simp [qinner]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_minus_weight` with the stated hypotheses. -/
lemma IZZ_minus_weight : bornWeight ghz (projMinus IZZ) = 0 := by
  rw [bornWeight, IZZ_minus_mulVec_ghz]
  simp [qinner]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.XXX_minus_weight` with the stated hypotheses. -/
lemma XXX_minus_weight : bornWeight ghz (projMinus XXX) = 0 := by
  rw [bornWeight, XXX_minus_mulVec_ghz]
  simp [qinner]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.X1_plus_mulVec_ghz` with the stated hypotheses. -/
lemma X1_plus_mulVec_ghz : (projPlus X1).mulVec ghz = ![1/2,0,0,1/2,1/2,0,0,1/2] := by
  ext i
  fin_cases i <;> simp [projPlus, X1, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.X1_minus_mulVec_ghz` with the stated hypotheses. -/
lemma X1_minus_mulVec_ghz : (projMinus X1).mulVec ghz = ![1/2,0,0,-1/2,-1/2,0,0,1/2] := by
  ext i
  fin_cases i <;> simp [projMinus, X1, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.X1_plus_weight` with the stated hypotheses. -/
lemma X1_plus_weight : bornWeight ghz (projPlus X1) = 1 := by
  rw [bornWeight, X1_plus_mulVec_ghz]
  simp [qinner, ghz]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.X1_minus_weight` with the stated hypotheses. -/
lemma X1_minus_weight : bornWeight ghz (projMinus X1) = 1 := by
  rw [bornWeight, X1_minus_mulVec_ghz]
  simp [qinner, ghz]
  norm_num

/-- The unnormalized `X1=+1` branch `(1+X1) ghz`. -/
noncomputable def psiX : GhzVec := (1 + X1).mulVec ghz

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.psiX_eq` with the stated hypotheses. -/
lemma psiX_eq : psiX = ![1,0,0,1,1,0,0,1] := by
  ext i
  fin_cases i <;> simp [psiX, X1, ghz, Matrix.mulVec, Matrix.one_apply,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.psiX_norm_sq` with the stated hypotheses. -/
lemma psiX_norm_sq : qinner psiX psiX = 4 := by
  rw [psiX_eq]
  simp [qinner]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_plus_on_psiX` with the stated hypotheses. -/
lemma ZZI_plus_on_psiX : (projPlus ZZI).mulVec psiX = ghz := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [projPlus, ZZI, zziDiag, Matrix.diagonal_apply, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_plus_on_psiX` with the stated hypotheses. -/
lemma IZZ_plus_on_psiX : (projPlus IZZ).mulVec psiX = psiX := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [projPlus, IZZ, izzDiag, Matrix.diagonal_apply, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight] <;> norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.ZZI_after_X1_weight` with the stated hypotheses. -/
lemma ZZI_after_X1_weight : bornWeight psiX (projPlus ZZI) = 2 := by
  rw [bornWeight, ZZI_plus_on_psiX]
  simp [qinner, psiX_eq, ghz]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitGhzBackaction.IZZ_after_X1_weight` with the stated hypotheses. -/
lemma IZZ_after_X1_weight : bornWeight psiX (projPlus IZZ) = 4 := by
  rw [bornWeight, IZZ_plus_on_psiX]
  exact psiX_norm_sq

/-- The measured `X1` enters the stabilizer of the `+1` branch. -/
lemma X1_mulVec_psiX : X1.mulVec psiX = psiX := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [X1, Matrix.mulVec, Fin.sum_univ_eight]

/-- `XXX` commutes with `X1` and remains in the stabilizer. -/
lemma XXX_mulVec_psiX : XXX.mulVec psiX = psiX := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [XXX, Matrix.mulVec, Fin.sum_univ_eight]

/-- `IZZ` commutes with `X1` and remains in the stabilizer. -/
lemma IZZ_mulVec_psiX : IZZ.mulVec psiX = psiX := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [IZZ, izzDiag, Matrix.diagonal, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- `ZZI` acts on the `X1=+1` branch with the opposite sign. -/
lemma ZZI_mulVec_psiX : ZZI.mulVec psiX = ![1,0,0,-1,-1,0,0,1] := by
  rw [psiX_eq]
  ext i
  fin_cases i <;> simp [ZZI, zziDiag, Matrix.diagonal, ghz, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_eight]

/-- The old `ZZI` stabilizer is removed after the `X1=+1` measurement. -/
lemma ZZI_not_stabilizes_psiX : ZZI.mulVec psiX ≠ psiX := by
  rw [ZZI_mulVec_psiX, psiX_eq]
  intro h
  have h3 : (-1 : ℝ) = 1 := by
    simpa using congrFun h 3
  norm_num at h3

/-- Product `X1 * XXX` still fixes the post-measurement state. -/
lemma X1_XXX_mulVec_psiX : (X1 * XXX).mulVec psiX = psiX := by
  rw [← Matrix.mulVec_mulVec, XXX_mulVec_psiX, X1_mulVec_psiX]

/-- Product `X1 * IZZ` still fixes the post-measurement state. -/
lemma X1_IZZ_mulVec_psiX : (X1 * IZZ).mulVec psiX = psiX := by
  rw [← Matrix.mulVec_mulVec, IZZ_mulVec_psiX, X1_mulVec_psiX]

/-- Product `XXX * IZZ` still fixes the post-measurement state. -/
lemma XXX_IZZ_mulVec_psiX : (XXX * IZZ).mulVec psiX = psiX := by
  rw [← Matrix.mulVec_mulVec, IZZ_mulVec_psiX, XXX_mulVec_psiX]

/-- The three GHZ stabilizers and the X1 post-measurement correlations. -/
theorem ghz_measurement_summary :
    ZZI.mulVec ghz = ghz ∧
    IZZ.mulVec ghz = ghz ∧
    XXX.mulVec ghz = ghz ∧
    bornWeight ghz (projPlus ZZI) = 2 ∧
    bornWeight ghz (projPlus IZZ) = 2 ∧
    bornWeight ghz (projPlus XXX) = 2 ∧
    bornWeight ghz (projPlus X1) = 1 ∧
    bornWeight ghz (projMinus X1) = 1 ∧
    bornWeight psiX (projPlus ZZI) = 2 ∧
    bornWeight psiX (projPlus IZZ) = 4 := by
  exact ⟨ZZI_mulVec_ghz, IZZ_mulVec_ghz, XXX_mulVec_ghz,
    ZZI_plus_weight, IZZ_plus_weight, XXX_plus_weight,
    X1_plus_weight, X1_minus_weight, ZZI_after_X1_weight,
    IZZ_after_X1_weight⟩

/-- Finite dynamic-stabilizer update for the GHZ `X1=+1` branch: the
measured operator enters, commuting old generators remain, the anticommuting
`ZZI` generator is removed, and representative products remain stabilizing. -/
theorem ghz_dynamic_stabilizer_update :
    X1.mulVec psiX = psiX ∧
    XXX.mulVec psiX = psiX ∧
    IZZ.mulVec psiX = psiX ∧
    ZZI.mulVec psiX ≠ psiX ∧
    (X1 * XXX).mulVec psiX = psiX ∧
    (X1 * IZZ).mulVec psiX = psiX ∧
    (XXX * IZZ).mulVec psiX = psiX := by
  exact ⟨X1_mulVec_psiX, XXX_mulVec_psiX, IZZ_mulVec_psiX,
    ZZI_not_stabilizes_psiX, X1_XXX_mulVec_psiX, X1_IZZ_mulVec_psiX,
    XXX_IZZ_mulVec_psiX⟩

end ThreeQubitGhzBackaction

end QecReproduction
