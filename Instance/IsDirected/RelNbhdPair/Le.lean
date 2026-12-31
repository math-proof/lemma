module
public import Instance.Preorder.RelNbhdPair
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part8
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section26
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section34
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section34.Part3
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Order.Cofinal
public import Mathlib.Algebra.Exact
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Structure.v1.Atlas.AlgebraicTopologyI.code.Section35
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/

public section

namespace CechCohomology

open TopologicalSpace SingularCohomology CategoryTheory

variable {X : Type} [TopologicalSpace X]

instance relNbhdPair_directed {K L : Set X} :
    IsDirected (RelNbhdPair K L) (· ≤ ·) where
  directed p q := ⟨⟨p.U ⊓ q.U, p.V ⊓ q.V,
    fun _ hx => ⟨p.hK hx, q.hK hx⟩,
    fun _ hx => ⟨p.hL hx, q.hL hx⟩,
    inf_le_inf p.hVU q.hVU⟩,
    ⟨inf_le_left, inf_le_left⟩, ⟨inf_le_right, inf_le_right⟩⟩

end CechCohomology
