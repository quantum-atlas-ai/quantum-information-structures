module

/-
# Constructive Shor9 single-error decoder table

This file extends the stabilizer-level Shor nine-qubit single-error analysis
with an explicit 28-entry error list and a finite syndrome lookup table.

`singleErrors` contains the zero error and the 27 nonzero single-qubit `X`,
`Z`, and `Y` errors.  `decoderTable` maps each error to its eight-bit
syndrome.  Block-internal `Z` errors can share a syndrome, so the table is not
a one-to-one code; `shor9Decode` returns the first table representative for the
observed syndrome, and correctness is stated modulo the Shor stabilizer:
`shor9Decode (syn e) + e ∈ Sset`.

This is a finite eight-bit syndrome lookup decoder.  It does not provide a
syndrome-measurement circuit, gate-level correction, 512-dimensional encoded
states, or a threshold theorem.
-/

public import QuantumInformationStructures.QecReproduction.Shor9SingleError
public import QuantumInformationStructures.QecReproduction.Shor9Distance

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace Shor9Decoder

open PauliSymplectic
open PauliSymplectic.Shor9
open Shor9SingleError
open Shor9Distance

/-- The zero error followed by the 27 nonzero single-qubit Pauli errors. -/
def singleErrors : List (PauliVec 9) :=
  [0,
   singleX (0 : Fin 9), singleX 1, singleX 2, singleX 3, singleX 4,
   singleX 5, singleX 6, singleX 7, singleX 8,
   singleZ (0 : Fin 9), singleZ 1, singleZ 2, singleZ 3, singleZ 4,
   singleZ 5, singleZ 6, singleZ 7, singleZ 8,
   singleY (0 : Fin 9), singleY 1, singleY 2, singleY 3, singleY 4,
   singleY 5, singleY 6, singleY 7, singleY 8]

/-- Source contract for `QecReproduction.Shor9Decoder.singleErrors_length` with the stated hypotheses. -/
lemma singleErrors_length : singleErrors.length = 28 := by
  decide

/-- Source contract for `QecReproduction.Shor9Decoder.singleErrors_nodup` with the stated hypotheses. -/
lemma singleErrors_nodup : singleErrors.Nodup := by
  decide

instance (e : PauliVec 9) : Decidable (IsSingleError e) := by
  unfold IsSingleError
  infer_instance

/-- Source contract for `QecReproduction.Shor9Decoder.singleErrors_all_isSingleError` with the stated hypotheses. -/
lemma singleErrors_all_isSingleError :
    singleErrors.all (fun e => decide (IsSingleError e)) = true := by
  decide

/-- Source contract for `QecReproduction.Shor9Decoder.singleErrors_isSingleError` with the stated hypotheses. -/
lemma singleErrors_isSingleError :
    ∀ e ∈ singleErrors, IsSingleError e := by
  intro e he
  have hall := singleErrors_all_isSingleError
  have hb : decide (IsSingleError e) = true := (List.all_eq_true.mp hall) e he
  exact of_decide_eq_true hb

/-- Explicit syndrome table for the 28 zero/single errors. -/
def decoderTable : List ((Fin 8 → ZMod 2) × PauliVec 9) :=
  singleErrors.map (fun e => (syn e, e))

/-- First-table representative decoder; unknown syndromes return zero. -/
def shor9Decode (s : Fin 8 → ZMod 2) : PauliVec 9 :=
  ((decoderTable.find? (fun p => p.1 = s)).map (fun p => p.2)).getD 0

end Shor9Decoder
end QecReproduction

namespace QecReproduction
namespace Shor9Decoder
open PauliSymplectic
open PauliSymplectic.Shor9
open Shor9SingleError

/-- Source contract for `QecReproduction.Shor9Decoder.errorOf_mem_singleErrors` with the stated hypotheses. -/
lemma errorOf_mem_singleErrors (p : ErrorIdx) : errorOf p ∈ singleErrors := by
  revert p
  decide

/-- Source contract for `QecReproduction.Shor9Decoder.shor9Decode_lookup_all` with the stated hypotheses. -/
lemma shor9Decode_lookup_all :
    singleErrors.all (fun e =>
      decide (shor9Decode (syn e) ∈ singleErrors ∧
        syn (shor9Decode (syn e)) = syn e)) = true := by
  decide

/-- Source contract for `QecReproduction.Shor9Decoder.shor9Decode_mem_singleErrors` with the stated hypotheses. -/
lemma shor9Decode_mem_singleErrors {e : PauliVec 9} (he : e ∈ singleErrors) :
    shor9Decode (syn e) ∈ singleErrors ∧
      syn (shor9Decode (syn e)) = syn e := by
  have hall := shor9Decode_lookup_all
  have hb : decide (shor9Decode (syn e) ∈ singleErrors ∧
      syn (shor9Decode (syn e)) = syn e) = true :=
    (List.all_eq_true.mp hall) e he
  exact of_decide_eq_true hb

end Shor9Decoder
end QecReproduction

namespace QecReproduction
namespace Shor9Decoder
open PauliSymplectic
open PauliSymplectic.Shor9
open Shor9SingleError
open Shor9Distance

/-- The constructive eight-bit lookup decoder corrects every zero/single
Pauli error up to the Shor stabilizer. -/
theorem shor9Decode_corrects (e : PauliVec 9) (he : IsSingleError e) :
    shor9Decode (syn e) + e ∈ Sset := by
  rcases (isSingleError_iff e).mp he with ⟨p, rfl⟩
  have hmem : errorOf p ∈ singleErrors := errorOf_mem_singleErrors p
  have hlook := shor9Decode_mem_singleErrors hmem
  have hf : IsSingleError (shor9Decode (syn (errorOf p))) :=
    singleErrors_isSingleError _ hlook.1
  have hp : IsSingleError (errorOf p) :=
    (isSingleError_iff (errorOf p)).mpr ⟨p, rfl⟩
  have hcoset : shor9Decode (syn (errorOf p)) + errorOf p ∈ S :=
    shor9_single_error_syndrome_coset_unique hf hp hlook.2
  exact mem_Sset_of_mem_S hcoset

end Shor9Decoder
end QecReproduction
