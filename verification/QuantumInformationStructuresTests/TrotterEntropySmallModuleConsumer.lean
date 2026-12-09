module

import QuantumInformationStructures.NptWerner8.KernelCheck
import QuantumInformationStructures.StrongEntropyDecomposition.Concentration

/-! Check theorem visibility and definition unfolding from an ordinary module. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumInformationStructures.StrongEntropyDecomposition
open NptWerner8
open scoped BigOperators

/-- Use the first entropy concentration inequality with its scalar hypotheses. -/
private theorem entropy_concentration {Ffull Facd Fd N C h δ : ℝ}
    (hFd : 0 ≤ Fd) (htraceD : Fd ≤ Facd) (htraceB : Facd ≤ Ffull)
    (hG : 0 < Ffull - Fd) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hdeficit : N / (Ffull - Fd) ≤ 1 - δ)
    (hestimate : (Ffull - Facd) - C * Real.sqrt h * Facd ≤ N - (Ffull - Fd)) :
    δ * (Ffull - Fd) + (Ffull - Facd) ≤ C * Real.sqrt h * Facd :=
  (concentration_bounds hFd htraceD htraceB hG hδ hC hdeficit hestimate).1

/-- Unfold the diagonal-input contraction through the finite kernel module. -/
private theorem contraction_entry_unfold (r : Word) (a b : Label) :
    contractionEntry r a b = ∑ x : Label, entries 1 r (word x x a b) := rfl
