module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

def bb6x6X0 : Finset (Fin 72) := {1, 2, 18, 39, 42, 48}
def bb6x6X1 : Finset (Fin 72) := {2, 3, 19, 40, 43, 49}
def bb6x6X2 : Finset (Fin 72) := {3, 4, 20, 41, 44, 50}
def bb6x6X3 : Finset (Fin 72) := {4, 5, 21, 36, 45, 51}
def bb6x6X4 : Finset (Fin 72) := {0, 5, 22, 37, 46, 52}
def bb6x6X5 : Finset (Fin 72) := {0, 1, 23, 38, 47, 53}
def bb6x6X6 : Finset (Fin 72) := {7, 8, 24, 45, 48, 54}
def bb6x6X7 : Finset (Fin 72) := {8, 9, 25, 46, 49, 55}
def bb6x6X8 : Finset (Fin 72) := {9, 10, 26, 47, 50, 56}
def bb6x6X9 : Finset (Fin 72) := {10, 11, 27, 42, 51, 57}
def bb6x6X10 : Finset (Fin 72) := {6, 11, 28, 43, 52, 58}
def bb6x6X11 : Finset (Fin 72) := {6, 7, 29, 44, 53, 59}
def bb6x6X12 : Finset (Fin 72) := {13, 14, 30, 51, 54, 60}
def bb6x6X13 : Finset (Fin 72) := {14, 15, 31, 52, 55, 61}
def bb6x6X14 : Finset (Fin 72) := {15, 16, 32, 53, 56, 62}
def bb6x6X15 : Finset (Fin 72) := {16, 17, 33, 48, 57, 63}
def bb6x6X16 : Finset (Fin 72) := {12, 17, 34, 49, 58, 64}
def bb6x6X17 : Finset (Fin 72) := {12, 13, 35, 50, 59, 65}
def bb6x6X18 : Finset (Fin 72) := {0, 19, 20, 57, 60, 66}
def bb6x6X19 : Finset (Fin 72) := {1, 20, 21, 58, 61, 67}
def bb6x6X20 : Finset (Fin 72) := {2, 21, 22, 59, 62, 68}
def bb6x6X21 : Finset (Fin 72) := {3, 22, 23, 54, 63, 69}
def bb6x6X22 : Finset (Fin 72) := {4, 18, 23, 55, 64, 70}
def bb6x6X23 : Finset (Fin 72) := {5, 18, 19, 56, 65, 71}
def bb6x6X24 : Finset (Fin 72) := {6, 25, 26, 36, 63, 66}
def bb6x6X25 : Finset (Fin 72) := {7, 26, 27, 37, 64, 67}
def bb6x6X26 : Finset (Fin 72) := {8, 27, 28, 38, 65, 68}
def bb6x6X27 : Finset (Fin 72) := {9, 28, 29, 39, 60, 69}
def bb6x6X28 : Finset (Fin 72) := {12, 31, 32, 36, 42, 69}
def bb6x6X29 : Finset (Fin 72) := {13, 32, 33, 37, 43, 70}
def bb6x6Z0 : Finset (Fin 72) := {3, 24, 30, 40, 41, 54}
def bb6x6Z1 : Finset (Fin 72) := {4, 25, 31, 36, 41, 55}
def bb6x6Z2 : Finset (Fin 72) := {5, 26, 32, 36, 37, 56}
def bb6x6Z3 : Finset (Fin 72) := {0, 27, 33, 37, 38, 57}
def bb6x6Z4 : Finset (Fin 72) := {1, 28, 34, 38, 39, 58}
def bb6x6Z5 : Finset (Fin 72) := {2, 29, 35, 39, 40, 59}
def bb6x6Z6 : Finset (Fin 72) := {0, 9, 30, 46, 47, 60}
def bb6x6Z7 : Finset (Fin 72) := {1, 10, 31, 42, 47, 61}
def bb6x6Z8 : Finset (Fin 72) := {2, 11, 32, 42, 43, 62}
def bb6x6Z9 : Finset (Fin 72) := {3, 6, 33, 43, 44, 63}
def bb6x6Z10 : Finset (Fin 72) := {4, 7, 34, 44, 45, 64}
def bb6x6Z11 : Finset (Fin 72) := {5, 8, 35, 45, 46, 65}
def bb6x6Z12 : Finset (Fin 72) := {0, 6, 15, 52, 53, 66}
def bb6x6Z13 : Finset (Fin 72) := {1, 7, 16, 48, 53, 67}
def bb6x6Z14 : Finset (Fin 72) := {2, 8, 17, 48, 49, 68}
def bb6x6Z15 : Finset (Fin 72) := {3, 9, 12, 49, 50, 69}
def bb6x6Z16 : Finset (Fin 72) := {4, 10, 13, 50, 51, 70}
def bb6x6Z17 : Finset (Fin 72) := {5, 11, 14, 51, 52, 71}
def bb6x6Z18 : Finset (Fin 72) := {6, 12, 21, 36, 58, 59}
def bb6x6Z19 : Finset (Fin 72) := {7, 13, 22, 37, 54, 59}
def bb6x6Z20 : Finset (Fin 72) := {8, 14, 23, 38, 54, 55}
def bb6x6Z21 : Finset (Fin 72) := {9, 15, 18, 39, 55, 56}
def bb6x6Z22 : Finset (Fin 72) := {10, 16, 19, 40, 56, 57}
def bb6x6Z23 : Finset (Fin 72) := {11, 17, 20, 41, 57, 58}
def bb6x6Z24 : Finset (Fin 72) := {12, 18, 27, 42, 64, 65}
def bb6x6Z25 : Finset (Fin 72) := {13, 19, 28, 43, 60, 65}
def bb6x6Z26 : Finset (Fin 72) := {14, 20, 29, 44, 60, 61}
def bb6x6Z27 : Finset (Fin 72) := {15, 21, 24, 45, 61, 62}
def bb6x6Z28 : Finset (Fin 72) := {18, 24, 33, 48, 70, 71}
def bb6x6Z29 : Finset (Fin 72) := {19, 25, 34, 49, 66, 71}

def bb6x6row (s : Finset (Fin 72)) : Fin 72 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def bb6x6Hx : Matrix (Fin 30) (Fin 72) (ZMod 2) :=
  ![bb6x6row bb6x6X0, bb6x6row bb6x6X1, bb6x6row bb6x6X2, bb6x6row bb6x6X3, bb6x6row bb6x6X4, bb6x6row bb6x6X5, bb6x6row bb6x6X6, bb6x6row bb6x6X7, bb6x6row bb6x6X8, bb6x6row bb6x6X9, bb6x6row bb6x6X10, bb6x6row bb6x6X11, bb6x6row bb6x6X12, bb6x6row bb6x6X13, bb6x6row bb6x6X14, bb6x6row bb6x6X15, bb6x6row bb6x6X16, bb6x6row bb6x6X17, bb6x6row bb6x6X18, bb6x6row bb6x6X19, bb6x6row bb6x6X20, bb6x6row bb6x6X21, bb6x6row bb6x6X22, bb6x6row bb6x6X23, bb6x6row bb6x6X24, bb6x6row bb6x6X25, bb6x6row bb6x6X26, bb6x6row bb6x6X27, bb6x6row bb6x6X28, bb6x6row bb6x6X29]

def bb6x6Hz : Matrix (Fin 30) (Fin 72) (ZMod 2) :=
  ![bb6x6row bb6x6Z0, bb6x6row bb6x6Z1, bb6x6row bb6x6Z2, bb6x6row bb6x6Z3, bb6x6row bb6x6Z4, bb6x6row bb6x6Z5, bb6x6row bb6x6Z6, bb6x6row bb6x6Z7, bb6x6row bb6x6Z8, bb6x6row bb6x6Z9, bb6x6row bb6x6Z10, bb6x6row bb6x6Z11, bb6x6row bb6x6Z12, bb6x6row bb6x6Z13, bb6x6row bb6x6Z14, bb6x6row bb6x6Z15, bb6x6row bb6x6Z16, bb6x6row bb6x6Z17, bb6x6row bb6x6Z18, bb6x6row bb6x6Z19, bb6x6row bb6x6Z20, bb6x6row bb6x6Z21, bb6x6row bb6x6Z22, bb6x6row bb6x6Z23, bb6x6row bb6x6Z24, bb6x6row bb6x6Z25, bb6x6row bb6x6Z26, bb6x6row bb6x6Z27, bb6x6row bb6x6Z28, bb6x6row bb6x6Z29]

/-- Source contract for `QecReproduction.bb6x6_compat` with the stated hypotheses. -/
theorem bb6x6_compat : bb6x6Hx * bb6x6Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.bb6x6Hx_rank_le` with the stated hypotheses. -/
lemma bb6x6Hx_rank_le : bb6x6Hx.rank ≤ 30 := Matrix.rank_le_height bb6x6Hx
/-- Source contract for `QecReproduction.bb6x6Hz_rank_le` with the stated hypotheses. -/
lemma bb6x6Hz_rank_le : bb6x6Hz.rank ≤ 30 := Matrix.rank_le_height bb6x6Hz

def bb6x6 : CssData (Fin 72) (Fin 30) (Fin 30) where
  hX := bb6x6Hx
  hZ := bb6x6Hz
  hcompat := bb6x6_compat

/-- Source contract for `QecReproduction.bb6x6_encodedQubits_ge_twelve` with the stated hypotheses. -/
lemma bb6x6_encodedQubits_ge_twelve : 12 ≤ bb6x6.encodedQubits := by
  unfold CssData.encodedQubits
  change 12 ≤ 72 - bb6x6Hx.rank - bb6x6Hz.rank
  have hx := bb6x6Hx_rank_le
  have hz := bb6x6Hz_rank_le
  omega

def hx30Row : Fin 30 → Fin 30 := ![1, 2, 6, 3, 11, 12, 9, 8, 5, 10, 13, 4, 7, 18, 15, 0, 20, 25, 22, 28, 17, 14, 21, 26, 16, 19, 23, 24, 27, 29]
def hx30Col : Fin 30 → Fin 72 := ![40, 41, 24, 45, 44, 30, 51, 10, 47, 11, 14, 52, 46, 0, 57, 48, 2, 7, 4, 31, 35, 15, 3, 8, 12, 1, 5, 6, 9, 13]
def hx30Minor : Matrix (Fin 30) (Fin 30) (ZMod 2) :=
  !![
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1
]
def hz30Row : Fin 30 → Fin 30 := ![2, 8, 9, 13, 12, 14, 5, 11, 6, 0, 3, 7, 1, 4, 21, 26, 10, 16, 18, 17, 24, 29, 19, 22, 27, 15, 20, 23, 25, 28]
def hz30Col : Fin 30 → Fin 72 := ![26, 32, 63, 67, 53, 68, 2, 35, 46, 30, 0, 47, 31, 1, 39, 29, 44, 4, 6, 5, 27, 25, 7, 10, 15, 3, 8, 11, 13, 18]
def hz30Minor : Matrix (Fin 30) (Fin 30) (ZMod 2) :=
  !![
  1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1
]
/-- Source contract for `QecReproduction.hx30Minor_eq` with the stated hypotheses. -/
lemma hx30Minor_eq : hx30Minor = bb6x6Hx.submatrix hx30Row hx30Col := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hx30Minor_zero` with the stated hypotheses. -/
lemma hx30Minor_zero : ∀ i j : Fin 30, j < i → hx30Minor i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hx30Minor_diag` with the stated hypotheses. -/
lemma hx30Minor_diag : ∀ i : Fin 30, hx30Minor i i = 1 := by
  decide

/-- Source contract for `QecReproduction.hx30Minor_block` with the stated hypotheses. -/
lemma hx30Minor_block : hx30Minor.BlockTriangular id := by
  intro i j hij
  exact hx30Minor_zero i j hij

/-- Source contract for `QecReproduction.hx30Minor_det` with the stated hypotheses. -/
lemma hx30Minor_det : hx30Minor.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hx30Minor_block]
  simp [hx30Minor_diag]

/-- Source contract for `QecReproduction.hx30Minor_rank` with the stated hypotheses. -/
lemma hx30Minor_rank : hx30Minor.rank = 30 := by
  have hunit : IsUnit hx30Minor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hx30Minor_det
  calc
    hx30Minor.rank = Fintype.card (Fin 30) := Matrix.rank_of_isUnit _ hunit
    _ = 30 := by norm_num

/-- Source contract for `QecReproduction.hz30Minor_eq` with the stated hypotheses. -/
lemma hz30Minor_eq : hz30Minor = bb6x6Hz.submatrix hz30Row hz30Col := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hz30Minor_zero` with the stated hypotheses. -/
lemma hz30Minor_zero : ∀ i j : Fin 30, j < i → hz30Minor i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hz30Minor_diag` with the stated hypotheses. -/
lemma hz30Minor_diag : ∀ i : Fin 30, hz30Minor i i = 1 := by
  decide

/-- Source contract for `QecReproduction.hz30Minor_block` with the stated hypotheses. -/
lemma hz30Minor_block : hz30Minor.BlockTriangular id := by
  intro i j hij
  exact hz30Minor_zero i j hij

/-- Source contract for `QecReproduction.hz30Minor_det` with the stated hypotheses. -/
lemma hz30Minor_det : hz30Minor.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hz30Minor_block]
  simp [hz30Minor_diag]

/-- Source contract for `QecReproduction.hz30Minor_rank` with the stated hypotheses. -/
lemma hz30Minor_rank : hz30Minor.rank = 30 := by
  have hunit : IsUnit hz30Minor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hz30Minor_det
  calc
    hz30Minor.rank = Fintype.card (Fin 30) := Matrix.rank_of_isUnit _ hunit
    _ = 30 := by norm_num

/-- Source contract for `QecReproduction.bb6x6Hx_rank_exact` with the stated hypotheses. -/
lemma bb6x6Hx_rank_exact : bb6x6Hx.rank = 30 := by
  apply le_antisymm
  · exact Matrix.rank_le_height bb6x6Hx
  · have hle : hx30Minor.rank ≤ bb6x6Hx.rank := by
      rw [hx30Minor_eq]
      exact Matrix.rank_submatrix_le bb6x6Hx hx30Row hx30Col
    rwa [hx30Minor_rank] at hle

/-- Source contract for `QecReproduction.bb6x6Hz_rank_exact` with the stated hypotheses. -/
lemma bb6x6Hz_rank_exact : bb6x6Hz.rank = 30 := by
  apply le_antisymm
  · exact Matrix.rank_le_height bb6x6Hz
  · have hle : hz30Minor.rank ≤ bb6x6Hz.rank := by
      rw [hz30Minor_eq]
      exact Matrix.rank_submatrix_le bb6x6Hz hz30Row hz30Col
    rwa [hz30Minor_rank] at hle

/-- Source contract for `QecReproduction.bb6x6_encodedQubits` with the stated hypotheses. -/
lemma bb6x6_encodedQubits : bb6x6.encodedQubits = 12 := by
  unfold CssData.encodedQubits
  change 72 - bb6x6Hx.rank - bb6x6Hz.rank = 12
  rw [bb6x6Hx_rank_exact, bb6x6Hz_rank_exact]


end QecReproduction
