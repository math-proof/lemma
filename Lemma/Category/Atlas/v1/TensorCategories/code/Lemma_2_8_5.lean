import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Def.v1.Atlas.TensorCategories.code.ZPlusModules.Part4
import Structure.ZPlusModule.IsZPlusDecomposition.All_Any_In.All_Function_Disjoint.All_Nonempty.All_IsActionClosed
import Lemma.Category.Atlas.v1.TensorCategories.code.ZPlusModules


/--
[Lemma_2_8_5](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Lemma_2_8_5.lean)
-/
@[path]
lemma Lemma_2_8_5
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
