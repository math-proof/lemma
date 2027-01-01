module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part7
public import Instance.Preorder.LesIndexType
public import Instance.IsDirected.RelNbhdPair.Le
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Directedness of the LES index type. -/
instance lesIndexDirected
    (X : Type) [TopologicalSpace X] (K L : Set X) :
    IsDirectedOrder (CechCohomology.lesIndexType X K L) :=
  CechCohomology.relNbhdPair_directed

end CechCohomology
