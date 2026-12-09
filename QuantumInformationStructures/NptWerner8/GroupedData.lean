module

public import QuantumInformationStructures.NptWerner8.Data
public import QuantumInformationStructures.NptWerner8.Tensor

@[expose] public section

/-! Grouped input-output indices for the fixed Choi matrices.

-/

set_option autoImplicit false

namespace NptWerner8

/-- Group the two input labels and the two output labels. -/
def wordEquiv : Pair × Pair ≃ Word where
  toFun x := word x.1.1 x.1.2 x.2.1 x.2.2
  invFun w := ((w 0, w 1), (w 2, w 3))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := word_eta

/-- The scaled Choi matrix of the local maps on input-output grouped indices. -/
def J : Choi Pair Pair :=
  (scaledJ.map (Int.castRingHom ℂ)).submatrix wordEquiv wordEquiv

/-- The scaled Choi matrix of the certificate on input-output grouped indices. -/
def Q : Choi Pair Pair :=
  ((scaledQ 1).map (Int.castRingHom ℂ)).submatrix wordEquiv wordEquiv

end NptWerner8
