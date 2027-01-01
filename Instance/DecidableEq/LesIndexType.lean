module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part7
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Classical decidable equality on the LES index type. -/
noncomputable instance lesIndexDecEq
    (X : Type) [TopologicalSpace X] (K L : Set X) :
    DecidableEq (CechCohomology.lesIndexType X K L) :=
  open Classical in inferInstance

end CechCohomology
