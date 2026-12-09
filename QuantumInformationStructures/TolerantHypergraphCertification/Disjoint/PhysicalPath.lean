module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalDensity
public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalBlockTrace

/-!

# Lüders histories and their first-outcome and remeasurement factors
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Matrix
open scoped Kronecker

abbrev Hit := Axis × Bool

def Hit.outcome (h : Hit) : Outcome := pauliOutcome h.1 h.2

theorem Hit.outcome_ne (h : Hit) : h.outcome ≠ .empty := by
  rcases h with ⟨a, b⟩
  cases a <;> cases b <;> decide

abbrev WirePath := List Hit

/-- The backward Lüders action of a wire's chronological measurements. -/
def pullback : WirePath → QMat Bool → QMat Bool
  | [], a => a
  | h :: hs, a => projector h.outcome * pullback hs a * projector h.outcome

theorem pullback_smul (hs : WirePath) (r : QComplex) (a : QMat Bool) :
    pullback hs (r • a) = r • pullback hs a := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [pullback, ih]

theorem pullback_append (hs ts : WirePath) (a : QMat Bool) :
    pullback (hs ++ ts) a = pullback hs (pullback ts a) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [pullback, ih]

def WirePath.effect (hs : WirePath) : QMat Bool := pullback hs 1

def WirePath.first (hs : WirePath) : Outcome :=
  hs.head?.elim .empty Hit.outcome

/-- The remeasurement multiplier of a chronological wire history. -/
def repeatMass : WirePath → ℚ
  | [] => 1
  | [_] => 1
  | h :: t :: ts => overlap h.outcome t.outcome * repeatMass (t :: ts)

theorem wire_effect_factor (hs : WirePath) :
    WirePath.effect hs = qc (repeatMass hs) • projector (WirePath.first hs) := by
  induction hs with
  | nil => simp [WirePath.effect, WirePath.first, pullback, repeatMass, projector]
  | cons h hs ih =>
    cases hs with
    | nil =>
      simpa [WirePath.effect, WirePath.first, pullback, repeatMass] using projector_square h.outcome
    | cons t ts =>
      change projector h.outcome * WirePath.effect (t :: ts) * projector h.outcome = _
      rw [ih]
      simp only [WirePath.first, List.head?_cons, Option.elim_some, repeatMass, Matrix.mul_smul,
        Matrix.smul_mul]
      rw [projector_sandwich _ _ h.outcome_ne t.outcome_ne, smul_smul, ← map_mul, mul_comm]

theorem repeatMass_append (hs : WirePath) (h : Hit) :
    repeatMass (hs ++ [h]) =
      repeatMass hs * (hs.getLast?.elim 1 fun t => overlap t.outcome h.outcome) := by
  induction hs with
  | nil => simp [repeatMass]
  | cons t ts ih =>
    cases ts with
    | nil => simp [repeatMass]
    | cons u us =>
      simpa only [List.cons_append, repeatMass, List.getLast?_cons_cons, mul_assoc] using
        congrArg (overlap t.outcome u.outcome * ·) ih

/-- The product of the local Kraus matrices, in the order they act on the input. -/
def wireKraus : WirePath → QMat Bool
  | [] => 1
  | h :: hs => wireKraus hs * projector h.outcome

theorem pullback_is_kraus (hs : WirePath) (a : QMat Bool) :
    pullback hs a = (wireKraus hs)ᴴ * a * wireKraus hs := by
  induction hs with
  | nil => simp [pullback, wireKraus]
  | cons h hs ih =>
    simp [pullback, wireKraus, ih, conjTranspose_mul, projector_adjoint, mul_assoc]

theorem wireKraus_append_hit (hs : WirePath) (h : Hit) :
    wireKraus (hs ++ [h]) = projector h.outcome * wireKraus hs := by
  induction hs with
  | nil => simp [wireKraus]
  | cons t ts ih => simp [wireKraus, ih, mul_assoc]

abbrev BlockPath := WirePath × WirePath × WirePath
abbrev CopyPath := Blocks BlockPath

def blockFirsts (p : BlockPath) : Effect :=
  (WirePath.first p.1, WirePath.first p.2.1, WirePath.first p.2.2)

def blockWeight (p : BlockPath) : ℚ :=
  repeatMass p.1 * (repeatMass p.2.1 * repeatMass p.2.2)

def blockMatrix (p : BlockPath) : QMat BlockBasis :=
  WirePath.effect p.1 ⊗ₖ (WirePath.effect p.2.1 ⊗ₖ WirePath.effect p.2.2)

def blockKraus (p : BlockPath) : QMat BlockBasis :=
  wireKraus p.1 ⊗ₖ (wireKraus p.2.1 ⊗ₖ wireKraus p.2.2)

theorem blockMatrix_is_kraus (p : BlockPath) :
    blockMatrix p = (blockKraus p)ᴴ * blockKraus p := by
  simp only [blockMatrix, blockKraus, WirePath.effect, pullback_is_kraus, mul_one,
    conjTranspose_kronecker, mul_kronecker_mul]

theorem blockMatrix_factor (p : BlockPath) :
    blockMatrix p = qc (blockWeight p) • blockEffect (blockFirsts p) := by
  simp only [blockMatrix, blockWeight, blockFirsts, blockEffect, wire_effect_factor,
    smul_kronecker, kronecker_smul, smul_smul, map_mul]
  congr 1
  ring

def copyFirsts : {m : ℕ} → CopyPath m → Copy m
  | 0, _ => ()
  | _ + 1, (p, ps) => (blockFirsts p, copyFirsts ps)

def copyWeight : {m : ℕ} → CopyPath m → ℚ
  | 0, _ => 1
  | _ + 1, (p, ps) => blockWeight p * copyWeight ps

def copyMatrix {m : ℕ} (p : CopyPath m) : QMat (Config m) :=
  tensor (Blocks.map blockMatrix p)

def copyKraus {m : ℕ} (p : CopyPath m) : QMat (Config m) :=
  tensor (Blocks.map blockKraus p)

theorem copyMatrix_is_kraus {m : ℕ} (p : CopyPath m) :
    copyMatrix p = (copyKraus p)ᴴ * copyKraus p := by
  induction m with
  | zero => simp [copyMatrix, copyKraus, tensor]
  | succ m ih =>
    obtain ⟨b, p⟩ := p
    change blockMatrix b ⊗ₖ copyMatrix p = (blockKraus b ⊗ₖ copyKraus p)ᴴ *
      (blockKraus b ⊗ₖ copyKraus p)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← blockMatrix_is_kraus, ← ih]

def copyEffect : {m : ℕ} → Copy m → QMat (Config m)
  | 0, _ => 1
  | _ + 1, (e, es) => blockEffect e ⊗ₖ copyEffect es

theorem copyMatrix_factor {m : ℕ} (p : CopyPath m) :
    copyMatrix p = qc (copyWeight p) • copyEffect (copyFirsts p) := by
  induction m with
  | zero => simp [copyMatrix, tensor, copyWeight, copyEffect]
  | succ m ih =>
    obtain ⟨b, p⟩ := p
    change blockMatrix b ⊗ₖ copyMatrix p = _
    simp only [copyEffect, copyFirsts, copyWeight, blockMatrix_factor, ih,
      smul_kronecker, kronecker_smul, smul_smul, map_mul]
    rw [mul_comm (qc (copyWeight p)) (qc (blockWeight b))]
    rfl

def referenceMassQ : {m : ℕ} → Copy m → ℚ
  | 0, _ => 1
  | _ + 1, (e, es) => bornAmplitude e 0 * referenceMassQ es

def replacementMassQ (w : Fin 8 → ℚ) : {m : ℕ} → Copy m → ℚ
  | 0, _ => 0
  | _ + 1, (e, es) =>
    (∑ s, w s * bornAmplitude e s) * referenceMassQ es +
      bornAmplitude e 0 * replacementMassQ w es

theorem trace_copy_reference {m : ℕ} (s : Copy m) :
    (copyEffect s * reference m).trace = qc (referenceMassQ s) := by
  induction m with
  | zero =>
    change ((1 : QMat Unit) * 1).trace = qc 1
    simp
  | succ m ih =>
    obtain ⟨b, s⟩ := s
    change ((blockEffect b ⊗ₖ copyEffect s) * (syndromeDensity 0 ⊗ₖ reference m)).trace = _
    rw [← mul_kronecker_mul, trace_kronecker, block_trace, ih]
    exact (map_mul qc _ _).symm

theorem trace_block_mixture (e : Effect) (w : Fin 8 → ℚ) :
    (blockEffect e * mixture w).trace = qc (∑ s, w s * bornAmplitude e s) := by
  simp [mixture, Matrix.mul_sum, Matrix.trace_smul, block_trace,
    smul_eq_mul, map_sum, map_mul]

theorem trace_copy_replacement {m : ℕ} (s : Copy m) (w : Fin 8 → ℚ) :
    (copyEffect s * replacement w m).trace = qc (replacementMassQ w s) := by
  induction m with
  | zero => simp [copyEffect, replacement, replacementMassQ]
  | succ m ih =>
    obtain ⟨b, s⟩ := s
    change ((blockEffect b ⊗ₖ copyEffect s) *
      (mixture w ⊗ₖ reference m + syndromeDensity 0 ⊗ₖ replacement w m)).trace = _
    simp [mul_add, ← mul_kronecker_mul, trace_kronecker, trace_block_mixture,
      trace_copy_reference, block_trace, ih, replacementMassQ, map_mul, map_add]

theorem referenceMassQ_cast {m : ℕ} (s : Copy m) :
    (referenceMassQ s : ℝ) = referenceBorn s := by
  induction m with
  | zero => simp [referenceMassQ, referenceBorn]
  | succ m ih =>
    obtain ⟨b, s⟩ := s
    simp [referenceMassQ, referenceBorn, ih]

theorem replacementMassQ_cast {m : ℕ} (s : Copy m) (w : Fin 8 → ℚ) :
    (replacementMassQ w s : ℝ) = singleReplacementBorn w s := by
  induction m with
  | zero => simp [replacementMassQ, singleReplacementBorn]
  | succ m ih =>
    obtain ⟨b, s⟩ := s
    simp only [replacementMassQ, singleReplacementBorn, sum_words, Rat.cast_add, Rat.cast_mul,
      referenceMassQ_cast s, ih s]

noncomputable def copyBranchMass {m : ℕ} (ρ : Density (Config m)) (p : CopyPath m) : ℝ :=
  (complexify (copyMatrix p) * ρ.val).trace.re

/-- A path mass is the trace of the actual unnormalized state after the scheduled Lüders operations. -/
theorem copyBranchMass_sandwich {m : ℕ} (ρ : Density (Config m)) (p : CopyPath m) :
    copyBranchMass ρ p =
    (complexify (copyKraus p) * ρ.val * (complexify (copyKraus p))ᴴ).trace.re := by
  unfold copyBranchMass
  rw [copyMatrix_is_kraus, complexify, Matrix.map_mul (f := toComplex)]
  have h : ((copyKraus p)ᴴ).map toComplex = ((copyKraus p).map toComplex)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [h]
  exact congrArg Complex.re
    (Matrix.trace_mul_cycle (complexify (copyKraus p)) ρ.val (complexify (copyKraus p))ᴴ).symm

/-- The complete physical path trace agrees with the L17 first table and the repeat factor. -/
theorem copyBranchMass_hard {m : ℕ} (hm : 0 < m) (side : Bool) (p : CopyPath m) :
    copyBranchMass (hardDensity hm side) p =
      (copyWeight p : ℝ) * (if side then (copyFirsts p).yes else (copyFirsts p).no) := by
  rw [copyBranchMass, hardDensity, trace_complexify_mul, copyMatrix_factor, hardMatrixQ,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_copy_replacement]
  change (toComplex (qc (copyWeight p) * (qc (1 / m) *
    qc (replacementMassQ (weight side) (copyFirsts p))))).re = _
  rw [← map_mul, ← map_mul, toComplex_qc, Complex.ratCast_re, Rat.cast_mul, Rat.cast_mul,
    replacementMassQ_cast]
  push_cast
  obtain ⟨hy, hn⟩ := physical_path_masses (copyFirsts p)
  cases side <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true, eq_self, hy, hn] <;> ring

end HypergraphCert.Physical
