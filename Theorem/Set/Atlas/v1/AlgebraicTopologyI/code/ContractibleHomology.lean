module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Def.v1.Atlas.AlgebraicTopologyI.code.ContractibleHomology.Part2

public section

open ContractibleHomology
open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex


/--
[singularHomology_isZero_of_contractible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ContractibleHomology.lean)
-/
public theorem singularHomology_isZero_of_contractible_eq
  {X Y : Type}
  [TopologicalSpace X]
  [TopologicalSpace Y]
  {X : Type}
  [TopologicalSpace X]
  [ContractibleSpace X]
  {n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  IsZero (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) := by
-- proof
  apply ContractibleHomology.singularHomology_isZero_of_contractible X n hn


-- created on 2026-10-23
