module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.Concepts.QecReproduction.PauliSymplectic

/-!
# Shor 9-qubit single-error syndromes and stabilizer-level correctability

This file works in the phase-free Pauli-vector model of `PauliSymplectic`:
a Pauli label is its `(X,Z)` support pair, global phases are omitted, and the
syndrome of an error is

`syn e g = omega (gens g) e`.

It defines the 27 nonidentity single-qubit Pauli errors
`singleX i`, `singleZ i`, `singleY i`, proves they are nonzero and pairwise
distinct, proves syndrome additivity/linearity, and proves that X and Y errors
have injective syndromes.

## Important correction: literal unique syndrome is false

The requested literal statement that *every* single Pauli error has a unique
syndrome is false for the Shor code: the three Z errors in one block have the
same two X-check syndromes.  For example `singleZ 0` and `singleZ 1` both have
the same syndrome, although they are distinct errors.  They differ by the
`ZZ` stabilizer `g1`.  Hence a decoder cannot return the original error for all
27 errors; the correct statement is uniqueness **modulo the stabilizer group**.

The file proves:

* `shor9_single_error_syndrome_injective_false`: the literal injectivity
  statement is false;
* `singleZ_zero_syndrome_eq_one` and `singleZ_zero_ne_one`: explicit witness;
* `singleError_syndrome_coset_unique`: equal single-error syndromes imply
  `e + f ∈ S`;
* `shor9_single_error_correctable_up_to_stabilizer`: there is a decoder with
  `decode (syn e) + e ∈ S` for every single error `e`.

This is the symplectic/stabilizer-level statement.  It does not construct the
512-dimensional encoded states, syndrome-measurement circuits, a gate-level
decoder, a threshold theorem, or a complete proof that the Shor code has
distance three.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace Shor9SingleError

open PauliSymplectic
open PauliSymplectic.Shor9

/-- A single X error on qubit `i`. -/
def singleX (i : Fin 9) : PauliVec 9 :=
  (Pi.single i (1 : ZMod 2), 0)

/-- A single Z error on qubit `i`. -/
def singleZ (i : Fin 9) : PauliVec 9 :=
  (0, Pi.single i (1 : ZMod 2))

/-- A single Y error on qubit `i`, in phase-free symplectic form. -/
def singleY (i : Fin 9) : PauliVec 9 :=
  singleX i + singleZ i

/-- The Shor-code syndrome vector, one bit per stabilizer generator. -/
def syn (e : PauliVec 9) : Fin 8 → ZMod 2 :=
  fun g => omega (gens g) e

/-- Source contract for `QecReproduction.Shor9SingleError.syn_zero` with the stated hypotheses. -/
lemma syn_zero : syn 0 = 0 := by
  funext g
  simp [syn, omega]

/-- Source contract for `QecReproduction.Shor9SingleError.syn_add` with the stated hypotheses. -/
lemma syn_add (a b : PauliVec 9) : syn (a + b) = syn a + syn b := by
  funext g
  change omega (gens g) (mul a b) = omega (gens g) a + omega (gens g) b
  exact omega_add_right (gens g) a b

/-- Source contract for `QecReproduction.Shor9SingleError.syn_singleX` with the stated hypotheses. -/
lemma syn_singleX (i : Fin 9) (g : Fin 8) :
    syn (singleX i) g = (gens g).2 i := by
  unfold syn singleX
  exact omega_single_left (gens g) i

/-- Source contract for `QecReproduction.Shor9SingleError.syn_singleZ` with the stated hypotheses. -/
lemma syn_singleZ (i : Fin 9) (g : Fin 8) :
    syn (singleZ i) g = (gens g).1 i := by
  unfold syn singleZ
  exact omega_single_right (gens g) i

/-- Source contract for `QecReproduction.Shor9SingleError.syn_singleY` with the stated hypotheses. -/
lemma syn_singleY (i : Fin 9) (g : Fin 8) :
    syn (singleY i) g = (gens g).2 i + (gens g).1 i := by
  rw [singleY, syn_add]
  change syn (singleX i) g + syn (singleZ i) g = _
  rw [syn_singleX, syn_singleZ]

/-- The 27 nonzero single-qubit Pauli errors: `k = 0,1,2` means X, Z, Y. -/
def singleError (k : Fin 3) (i : Fin 9) : PauliVec 9 :=
  if k = 0 then singleX i else if k = 1 then singleZ i else singleY i

/-- An index for the zero error and the 27 nonidentity single errors. -/
abbrev ErrorIdx := Option (Fin 3 × Fin 9)

def errorOf : ErrorIdx → PauliVec 9
  | none => 0
  | some p => singleError p.1 p.2

/-- A stabilizer element with explicitly chosen coefficients of `gens`. -/
def InS (x : PauliVec 9) : Prop :=
  ∃ c : Fin 8 → ZMod 2, (∑ i, c i • gens i) = x

instance (x : PauliVec 9) : Decidable (InS x) := by
  unfold InS
  infer_instance

/-- Source contract for `QecReproduction.Shor9SingleError.InS_mem_S` with the stated hypotheses. -/
lemma InS_mem_S {x : PauliVec 9} (h : InS x) : x ∈ S := by
  rcases h with ⟨c, rfl⟩
  exact Submodule.sum_mem S (fun i _ =>
    Submodule.smul_mem S (c i) (Submodule.subset_span ⟨i, rfl⟩))

/-- Source contract for `QecReproduction.Shor9SingleError.errorOf_injective` with the stated hypotheses. -/
theorem errorOf_injective : Function.Injective errorOf := by
  decide

/-- Source contract for `QecReproduction.Shor9SingleError.singleError_ne_zero` with the stated hypotheses. -/
theorem singleError_ne_zero (k : Fin 3) (i : Fin 9) : singleError k i ≠ 0 := by
  intro h
  have h' : errorOf (some (k, i)) = errorOf none := by
    simpa [errorOf] using h
  have hsome : (some (k, i) : ErrorIdx) = none := errorOf_injective h'
  simp at hsome

/-- Source contract for `QecReproduction.Shor9SingleError.singleError_pairwise_distinct` with the stated hypotheses. -/
theorem singleError_pairwise_distinct {k l : Fin 3} {i j : Fin 9}
    (h : singleError k i = singleError l j) : (k, i) = (l, j) := by
  have h' : errorOf (some (k, i)) = errorOf (some (l, j)) := by
    simpa [errorOf] using h
  exact Option.some.inj (errorOf_injective h')

/-- The zero error or one of the 27 nonidentity single-qubit errors. -/
def IsSingleError (e : PauliVec 9) : Prop :=
  e = 0 ∨ (∃ i, e = singleX i) ∨ (∃ i, e = singleZ i) ∨ (∃ i, e = singleY i)

/-- Source contract for `QecReproduction.Shor9SingleError.isSingleError_iff` with the stated hypotheses. -/
lemma isSingleError_iff (e : PauliVec 9) :
    IsSingleError e ↔ ∃ p : ErrorIdx, errorOf p = e := by
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (0, i), by simp [errorOf, singleError]⟩
    · exact ⟨some (1, i), by simp [errorOf, singleError]⟩
    · exact ⟨some (2, i), by simp [errorOf, singleError]⟩
  · rintro ⟨p, rfl⟩
    cases p with
    | none => exact Or.inl rfl
    | some p =>
      rcases p with ⟨k, i⟩
      fin_cases k <;> simp [IsSingleError, errorOf, singleError]

/-- Every nonidentity single error has a nonzero syndrome. -/
theorem singleError_syndrome_ne_zero :
    ∀ (k : Fin 3) (i : Fin 9), syn (singleError k i) ≠ 0 := by
  decide

/-- Source contract for `QecReproduction.Shor9SingleError.singleX_syndrome_injective` with the stated hypotheses. -/
theorem singleX_syndrome_injective :
    Function.Injective (fun i : Fin 9 => syn (singleX i)) := by
  decide

/-- Source contract for `QecReproduction.Shor9SingleError.singleY_syndrome_injective` with the stated hypotheses. -/
theorem singleY_syndrome_injective :
    Function.Injective (fun i : Fin 9 => syn (singleY i)) := by
  decide

/-- Within a block, distinct Z errors can share a syndrome. -/
theorem singleZ_zero_syndrome_eq_one : syn (singleZ 0) = syn (singleZ 1) := by
  decide

/-- Source contract for `QecReproduction.Shor9SingleError.singleZ_zero_ne_one` with the stated hypotheses. -/
theorem singleZ_zero_ne_one : singleZ 0 ≠ singleZ 1 := by
  decide

/-- Source contract for `QecReproduction.Shor9SingleError.singleZ_syndrome_not_injective` with the stated hypotheses. -/
theorem singleZ_syndrome_not_injective :
    ¬ Function.Injective (fun i : Fin 9 => syn (singleZ i)) := by
  decide

/-- The literal statement “all 27 single errors have distinct syndromes” is
false; the counterexample is `singleZ 0` versus `singleZ 1`. -/
theorem shor9_single_error_syndrome_injective_false :
    ¬ (∀ e f : PauliVec 9, IsSingleError e → IsSingleError f →
        syn e = syn f → e = f) := by
  intro h
  have h01 : singleZ 0 = singleZ 1 :=
    h (singleZ 0) (singleZ 1)
      (by simp [IsSingleError])
      (by simp [IsSingleError])
      singleZ_zero_syndrome_eq_one
  exact singleZ_zero_ne_one h01

/-- Finite check of the coset statement for all zero/single errors. -/
theorem singleError_syndrome_coset_unique_aux :
    ∀ p q : ErrorIdx,
      syn (errorOf p) = syn (errorOf q) → InS (errorOf p + errorOf q) := by
  decide

/-- Equal single-error syndromes identify the same coset modulo the Shor
stabilizer `S`. -/
theorem shor9_single_error_syndrome_coset_unique {e f : PauliVec 9}
    (he : IsSingleError e) (hf : IsSingleError f) (h : syn e = syn f) :
    e + f ∈ S := by
  rcases (isSingleError_iff e).mp he with ⟨p, rfl⟩
  rcases (isSingleError_iff f).mp hf with ⟨q, rfl⟩
  exact InS_mem_S (singleError_syndrome_coset_unique_aux p q h)

/-- A finite decoder: choose any single error with the observed syndrome,
otherwise return the zero error. -/
noncomputable def decode (s : Fin 8 → ZMod 2) : PauliVec 9 := by
  classical
  exact if h : ∃ p : ErrorIdx, syn (errorOf p) = s then errorOf (Classical.choose h) else 0

/-- Source contract for `QecReproduction.Shor9SingleError.decode_syn_coset` with the stated hypotheses. -/
theorem decode_syn_coset {e : PauliVec 9} (he : IsSingleError e) :
    decode (syn e) + e ∈ S := by
  classical
  have h : ∃ p : ErrorIdx, syn (errorOf p) = syn e := by
    rcases (isSingleError_iff e).mp he with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  have hchoose : syn (errorOf (Classical.choose h)) = syn e :=
    Classical.choose_spec h
  have he' : IsSingleError (errorOf (Classical.choose h)) :=
    (isSingleError_iff _).mpr ⟨Classical.choose h, rfl⟩
  have hmem : errorOf (Classical.choose h) + e ∈ S :=
    shor9_single_error_syndrome_coset_unique he' he hchoose
  have hdec : decode (syn e) = errorOf (Classical.choose h) := by
    unfold decode
    rw [dite_eq_left h]
  rw [hdec]
  exact hmem

/-- Stabilizer-level correctability of every zero/single Pauli error. -/
theorem shor9_single_error_correctable_up_to_stabilizer :
    ∃ decode : (Fin 8 → ZMod 2) → PauliVec 9,
      ∀ e : PauliVec 9, IsSingleError e → decode (syn e) + e ∈ S :=
  ⟨decode, fun e he => decode_syn_coset (e := e) he⟩

end Shor9SingleError
end QecReproduction
