module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Target
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-!

# Matrix semantics of the disjoint CCZ hard pair
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Matrix
open scoped Kronecker ComplexOrder

abbrev QComplex := QuadraticAlgebra ℚ (-1) 0

def qc : ℚ →+* QComplex := algebraMap ℚ QComplex

noncomputable def toComplex : QComplex →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by apply Complex.ext <;> simp
  map_mul' z w := by
    apply Complex.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring

@[simp] theorem toComplex_qc (q : ℚ) : toComplex (qc q) = (q : ℂ) := by
  apply Complex.ext <;> simp [toComplex, qc]

@[simp] theorem toComplex_star (q : QComplex) : toComplex (star q) = star (toComplex q) := by
  apply Complex.ext <;> simp [toComplex]

abbrev QMat (ι : Type) := Matrix ι ι QComplex
abbrev BlockBasis := Bool × (Bool × Bool)

def basisWord (x : BlockBasis) : Fin 8 :=
  ⟨x.1.toNat + 2 * x.2.1.toNat + 4 * x.2.2.toNat, by
    rcases x with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide⟩

def qTrace {ι : Type} [Fintype ι] (a : QMat ι) : ℚ := a.trace.re

def rawBra (o : Outcome) (b : Bool) : QComplex :=
  let z := bra o false b
  ⟨z.1, z.2⟩

/-- The signed X/Y/Z projector, with the empty outcome representing the identity. -/
def projector (o : Outcome) : QMat Bool :=
  if o = .empty then 1 else
    Matrix.of fun i j => qc (if isXY o then 1 / 2 else 1) * star (rawBra o i) * rawBra o j

def overlap (o p : Outcome) : ℚ := qTrace (projector p * projector o)

set_option maxRecDepth 4096 in
/-- Pulling a later local effect back through an earlier Lüders outcome. -/
theorem projector_sandwich (o p : Outcome) (ho : o ≠ .empty) (hp : p ≠ .empty) :
    projector o * projector p * projector o = qc (overlap o p) • projector o := by
  cases o <;> cases p <;> try contradiction
  all_goals apply Matrix.ext; intro i j; cases i <;> cases j <;> decide +kernel

theorem projector_square (o : Outcome) : projector o * projector o = projector o := by
  apply Matrix.ext
  intro i j
  cases o <;> cases i <;> cases j <;> decide +kernel

theorem projector_adjoint (o : Outcome) : (projector o)ᴴ = projector o := by
  apply Matrix.ext
  intro i j
  cases o <;> cases i <;> cases j <;> decide +kernel

theorem overlap_eq (a b : Axis) (s t : Bool) :
    overlap (pauliOutcome a s) (pauliOutcome b t) = pauliOverlap a b s t := by
  cases a <;> cases b <;> cases s <;> cases t <;> decide +kernel

theorem overlap_complement (a b : Axis) (s : Bool) :
    overlap (pauliOutcome a s) (pauliOutcome b false) =
      1 - overlap (pauliOutcome a s) (pauliOutcome b true) := by
  cases a <;> cases b <;> cases s <;> decide +kernel

def blockEffect (e : Effect) : QMat BlockBasis :=
  projector e.1 ⊗ₖ (projector e.2.1 ⊗ₖ projector e.2.2)

def sign (s : Fin 8) (i : BlockBasis) : QComplex := qc (syndromeSign s (basisWord i))

/-- The normalized rank-one projector of one CCZ syndrome ket. -/
def syndromeDensity (s : Fin 8) : QMat BlockBasis :=
  qc (1 / 8) • vecMulVec (sign s) (star ∘ sign s)

set_option maxHeartbeats 0 in
/-- The syndrome kets are orthonormal, including the reference syndrome. -/
theorem syndrome_trace (s : Fin 8) :
    (syndromeDensity 0 * syndromeDensity s).trace = qc (if s = 0 then 1 else 0) := by
  revert s
  decide +kernel

theorem syndrome_unit_trace (s : Fin 8) : (syndromeDensity s).trace = 1 := by
  revert s
  decide +kernel

end HypergraphCert.Physical
