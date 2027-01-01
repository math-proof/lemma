module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part7
public import Instance.Nonempty.RelNbhdPair
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Nonemptiness of the LES index type. -/
instance lesIndexNonempty
    (X : Type) [TopologicalSpace X] (K L : Set X) :
    Nonempty (CechCohomology.lesIndexType X K L) :=
  CechCohomology.relNbhdPair_nonempty

end CechCohomology
