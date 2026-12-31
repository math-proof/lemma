module

public import Mathlib.Data.Vector.MapLemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Lemma.Nat.EqMin_SubMulS
public import Lemma.Nat.EqAddMulDiv
public import Lemma.List.Prod.eq.MulProdS
public import Theorem.Algebra.Power.Part2
public import Class.OuterProd.Type.Type.OutParamType
public import Notation.Infixl.Outer
public import Syntax.Macro.Term.IsConstant
public import Instance.Data.List.List

open Nat Lean
open scoped BigOperators


@[expose] public section

namespace List.Vector

/--
Implement the instance for Vector
-/
instance : IsConstant (Vector α n) where
  is_constant v := v.val is constant

end List.Vector
