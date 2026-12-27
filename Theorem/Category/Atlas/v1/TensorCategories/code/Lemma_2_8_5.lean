module

public import Mathlib
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Def.v1.Atlas.TensorCategories.code.ZPlusModules.Part4
public import Structure.ZPlusModule.IsZPlusDecomposition.All_Any_In.All_Function_Disjoint.All_Nonempty.All_IsActionClosed
public import Lemma.Category.Atlas.v1.TensorCategories.code.ZPlusModules

public section


/--
[Lemma_2_8_5](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Lemma_2_8_5.lean)
-/
public theorem Lemma_2_8_5
  [DecidableEq ι]
  [Fintype ι]
  {R : ZPlusRing ι}
  [DecidableEq κ]
  [Fintype κ]
  {M : ZPlusModule R κ}
-- given
  (hindec : M.IsIndecomposable)
  (hexact : M.IsExact) :
-- imply
  M.IsIrreducible :=
-- proof
  M.lemma_2_8_5 hindec hexact


-- created on 2026-10-23
