module
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section34.Part3
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section34
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section36.Part2
public import Instance.AddCommGroup.RelCechFamily
open CategoryTheory AlgebraicTopology Limits TopologicalSpace MonoidalCategory


public section
noncomputable section

namespace FullyRelativeCapProduct

variable (R : Type) [CommRing R]

/-- Transport the `R`-module structure from `relCohomOfPair` to its underlying
type `relCechFamily`. -/
instance relCechFamily_module {X : TopCat.{0}} {K L : Set X}
    (p : ℕ) (pair : OpenNbhdPair K L) :
    Module R (relCechFamily R p pair) :=
  (relCohomOfPair R pair p).isModule

end FullyRelativeCapProduct
