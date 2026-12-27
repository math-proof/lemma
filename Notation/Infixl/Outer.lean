module
public import Mathlib.Data.Vector.MapLemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Class.Data.Vector.Basic.Part2
@[expose] public section
open Nat Lean
open scoped BigOperators


infixl:100 " ⊗ᵒ " => OuterProd.outer
