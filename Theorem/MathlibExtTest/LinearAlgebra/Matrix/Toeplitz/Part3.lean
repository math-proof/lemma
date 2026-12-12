module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order
public import Def.LinearAlgebra.Matrix.Toeplitz
public import Lemma.Matrix.Toeplitz
public import Def.MathlibExtTest.LinearAlgebra.Matrix.Toeplitz.Part2
open MetaMathlibExt Matrix
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/LinearAlgebra/Matrix/Toeplitz.lean -/
/-- A symmetric Toeplitz matrix is Toeplitz. -/

example : IsToeplitzMatrix symm3 := Toeplitz.isToeplitz symm3_isSymmToeplitz

/-- Symmetry consequence: off-diagonal entries commute. -/
example : symm3 ⟨0, by omega⟩ ⟨2, by omega⟩ =
    symm3 ⟨2, by omega⟩ ⟨0, by omega⟩ :=
  Toeplitz.entry_comm (h := symm3_isSymmToeplitz)

