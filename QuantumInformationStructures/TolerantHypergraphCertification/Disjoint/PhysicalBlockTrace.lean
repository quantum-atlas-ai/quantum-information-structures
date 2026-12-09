module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalMatrix

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Matrix
open scoped Kronecker

abbrev ZComplex := QuadraticAlgebra ℤ (-1) 0

def toQComplex : ZComplex →+* QComplex :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (-1) 0

def projectorNumerator (o : Outcome) : Matrix Bool Bool ZComplex :=
  if o = .empty then 1 else Matrix.of fun i j =>
    let a := bra o false i
    let b := bra o false j
    star (⟨a.1, a.2⟩ : ZComplex) * ⟨b.1, b.2⟩

def projectorScale (o : Outcome) : ℚ := if isXY o then 1 / 2 else 1

theorem projector_eq_numerator (o : Outcome) :
    projector o = qc (projectorScale o) • (projectorNumerator o).map toQComplex := by
  apply Matrix.ext
  intro i j
  cases o <;> cases i <;> cases j <;> decide +kernel

def syndromeNumerator (s : Fin 8) : Matrix BlockBasis BlockBasis ZComplex :=
  vecMulVec (fun i => ⟨syndromeSign s (basisWord i), 0⟩)
    (fun i => ⟨syndromeSign s (basisWord i), 0⟩)

theorem syndrome_eq_numerator (s : Fin 8) :
    syndromeDensity s = qc (1 / 8) • (syndromeNumerator s).map toQComplex := by
  apply Matrix.ext
  intro i j
  rcases i with ⟨a, b, c⟩
  rcases j with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    revert s <;> decide +kernel

def blockNumerator (e : Effect) : Matrix BlockBasis BlockBasis ZComplex :=
  projectorNumerator e.1 ⊗ₖ (projectorNumerator e.2.1 ⊗ₖ projectorNumerator e.2.2)

def blockScale (e : Effect) : ℚ :=
  projectorScale e.1 * (projectorScale e.2.1 * projectorScale e.2.2)

theorem map_kronecker_toQComplex {ι κ : Type}
    (a : Matrix ι ι ZComplex) (b : Matrix κ κ ZComplex) :
    (a ⊗ₖ b).map toQComplex = a.map toQComplex ⊗ₖ b.map toQComplex := by
  apply Matrix.ext
  intro i j
  exact map_mul toQComplex _ _

theorem block_eq_numerator (e : Effect) :
    blockEffect e = qc (blockScale e) • (blockNumerator e).map toQComplex := by
  simp only [blockEffect, projector_eq_numerator, smul_kronecker, kronecker_smul, smul_smul,
    ← map_mul, blockScale, blockNumerator, map_kronecker_toQComplex]
  congr 2
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem check_born (e : Effect) (s : Fin 8) :
    qc (blockScale e * (1 / 8)) * toQComplex (blockNumerator e * syndromeNumerator s).trace =
      qc (bornAmplitude e s) := by
  rcases e with ⟨a, b, c⟩
  cases a <;> cases b <;> revert c s <;> decide +kernel

/-- Exact matrix Born trace for all 343 partial block effects and all eight syndromes. -/
theorem block_trace (e : Effect) (s : Fin 8) :
    (blockEffect e * syndromeDensity s).trace = qc (bornAmplitude e s) := by
  rw [block_eq_numerator, syndrome_eq_numerator, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_smul, ← map_mul,
    ← Matrix.map_mul (f := toQComplex), ← AddMonoidHom.map_trace]
  exact check_born e s

end HypergraphCert.Physical
