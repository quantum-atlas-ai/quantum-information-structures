module

public import QuantumInformationStructures.NptWerner8.Data

@[expose] public section

/-! The five ordered representatives used for exact Choi matrix arithmetic.

-/

set_option autoImplicit false

namespace NptWerner8

abbrev Quad := Label × Label × Label × Label

/-- A tuple as a function on the four tensor positions. -/
def Quad.toWord (w : Quad) : Word := word w.1 w.2.1 w.2.2.1 w.2.2.2

/-- The five sorted phase vectors of a computational word. -/
def refProfile : Fin 5 → List ℤ :=
  ![[-3,0,0,0,0,0,0,1],
    [-2,-1,0,0,0,0,0,1],
    [-1,-1,-1,0,0,0,0,1],
    [-2,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0]]

/-- The representative words when the positive axis is 1. -/
def referenceOne : Fin 5 → List Quad :=
  ![[(0,7,0,0)],
   [(0,7,0,1), (0,7,1,0), (1,7,0,0)],
   [(0,7,1,2), (0,7,2,1), (1,7,0,2), (1,7,2,0), (2,7,0,1), (2,7,1,0)],
   [(0,0,0,0), (0,1,0,1), (0,1,1,0), (0,2,0,2), (0,2,2,0), (0,3,0,3), (0,3,3,0),
    (0,4,0,4), (0,4,4,0), (0,5,0,5), (0,5,5,0), (0,6,0,6), (0,6,6,0), (0,7,0,7),
    (0,7,7,0), (1,1,0,0), (2,2,0,0), (3,3,0,0), (4,4,0,0), (5,5,0,0), (6,6,0,0),
    (7,7,0,0)],
   [(0,0,0,1), (0,0,1,0), (0,1,1,1), (0,2,1,2), (0,2,2,1), (0,3,1,3), (0,3,3,1),
    (0,4,1,4), (0,4,4,1), (0,5,1,5), (0,5,5,1), (0,6,1,6), (0,6,6,1), (0,7,1,7),
    (0,7,7,1), (1,0,0,0), (1,1,0,1), (1,1,1,0), (1,2,0,2), (1,2,2,0), (1,3,0,3),
    (1,3,3,0), (1,4,0,4), (1,4,4,0), (1,5,0,5), (1,5,5,0), (1,6,0,6), (1,6,6,0),
    (1,7,0,7), (1,7,7,0), (2,2,0,1), (2,2,1,0), (3,3,0,1), (3,3,1,0), (4,4,0,1),
    (4,4,1,0), (5,5,0,1), (5,5,1,0), (6,6,0,1), (6,6,1,0), (7,7,0,1), (7,7,1,0)]]

/-- Exchange axes 0 and 1 in a computational tuple. -/
def swapInputs (x : Quad) : Quad := (x.2.1, x.1, x.2.2.1, x.2.2.2)

/-- The representative words in the ordering used by the certificate. -/
def reference (axis : Axis) (j : Fin 5) : List Quad :=
  if axis = 0 then (referenceOne j).map swapInputs else referenceOne j

/-- The dimension of each of the five representative blocks. -/
def blockSize : Fin 5 → ℕ := ![1, 3, 6, 22, 42]

/-- The lists of representative tuples have the declared lengths. -/
theorem reference_length (axis : Axis) (j : Fin 5) :
    (reference axis j).length = blockSize j := by
  have h : ∀ j : Fin 5, (referenceOne j).length = blockSize j := by decide +kernel
  unfold reference
  split
  · rw [List.length_map]
    exact h j
  · exact h j

/-- The computational word at a coordinate of a representative block. -/
def referenceWord (axis : Axis) (j : Fin 5) (i : Fin (blockSize j)) : Word :=
  ((reference axis j).get (Fin.cast (reference_length axis j).symm i)).toWord

end NptWerner8
