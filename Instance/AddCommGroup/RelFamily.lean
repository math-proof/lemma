module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part8
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Additive group structure on each fibre of `relFamily`. -/
noncomputable instance relFamily_acg
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    AddCommGroup (CechCohomology.relFamily X K L p i) :=
  CechCohomology.relCechFam_addCommGroup p i

end CechCohomology
