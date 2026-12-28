module
public import Theorem.Combinatorics.Enumerative.SubtractiveMethods
@[expose] public section
open AlgebraicCombinatorics.SubtractiveMethods


/-- Equivalence between sign tuples and subsets of `[d]` -/
def Nat.signTupleEquivSubset (d : ℕ) : (Fin d → ZMod 2) ≃ Finset (Fin d) := {
  toFun := signTupleToSubset
  invFun := subsetToSignTuple
  left_inv := subsetToSignTuple_signTupleToSubset
  right_inv := signTupleToSubset_subsetToSignTuple
}
