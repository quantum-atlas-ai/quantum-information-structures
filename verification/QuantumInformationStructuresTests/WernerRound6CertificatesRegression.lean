import QuantumInformationStructures.WernerThreeCopyReconstruction.Round6Certificates

/-!

# Round 6 certificate consumers
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open QuantumInformationStructures.WernerThreeCopyReconstruction

example : q2Form 3 (1 / 2) (achieverB 3 0 1) = 0 := by
  rw [q2Form_achieverB 3 0 1 (by decide)]
  norm_num

example : (achieverB 3 0 1).rank = 2 :=
  rank_achieverB 3 0 1 (by decide)

example (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (u v : Fin d × Fin d → ℂ) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * frobSq (vecOuter u v)
      ≤ q2Form d α (vecOuter u v) :=
  q2Form_ge_sharp_vecOuter d hα0 hα1 u v

example (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d (achieverC d a b))
        + frobSq (ptrace2 d (achieverC d a b)) + frobSq (ptrace3 d (achieverC d a b)))
      = (((8 : ℝ)) : ℂ) * frobSq (achieverC d a b)
        + (((2 : ℝ)) : ℂ) * (frobSq (ptrace12 d (achieverC d a b))
          + frobSq (ptrace13 d (achieverC d a b)) + frobSq (ptrace23 d (achieverC d a b)))
        - star (ptrace123 d (achieverC d a b)) * ptrace123 d (achieverC d a b) :=
  endpoint_iii3_achiever d a b hab

example (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hI : frobSq (bptrace1 C) + frobSq (bptrace2 C)
      ≤ (((3 : ℝ)) : ℂ) * frobSq C)
    (hII : frobSq (bptrace1 C) + frobSq (bptrace2 C)
      ≤ (((2 : ℝ)) : ℂ) * frobSq C + (((1 / 2 : ℝ)) : ℂ)
          * (star (Matrix.trace C) * Matrix.trace C)) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * frobSq C ≤ q2Form d α C :=
  q2Form_ge_of_endpoints d hα0 hα1 C hI hII

example (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
    (hI : frobSq (ptrace1 d C) + frobSq (ptrace2 d C) + frobSq (ptrace3 d C)
      ≤ (((4 : ℝ)) : ℂ) * frobSq C)
    (hII : (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d C) + frobSq (ptrace2 d C)
          + frobSq (ptrace3 d C))
      ≤ (((11 : ℝ)) : ℂ) * frobSq C + (frobSq (ptrace12 d C)
          + frobSq (ptrace13 d C) + frobSq (ptrace23 d C)))
    (hIII : (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d C) + frobSq (ptrace2 d C)
          + frobSq (ptrace3 d C))
      ≤ (((8 : ℝ)) : ℂ) * frobSq C + (((2 : ℝ)) : ℂ) * (frobSq (ptrace12 d C)
          + frobSq (ptrace13 d C) + frobSq (ptrace23 d C))
          - star (ptrace123 d C) * ptrace123 d C) :
    (((1 - 2 * α) * (1 - α) ^ 2 : ℝ) : ℂ) * frobSq C ≤ qForm d α C :=
  qForm_ge_of_endpoints d hα0 hα1 C hI hII hIII
