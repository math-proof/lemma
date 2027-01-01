module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part7
public import Instance.Preorder.RelNbhdPair
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Preorder on the LES index type, inherited from `relNbhdPair_preorder`. -/
instance lesIndexPreorder
    (X : Type) [TopologicalSpace X] (K L : Set X) :
    Preorder (CechCohomology.lesIndexType X K L) :=
  CechCohomology.relNbhdPair_preorder

end CechCohomology
