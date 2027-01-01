module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part10
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Additive group structure on each fibre of `absLFamily`. -/
noncomputable instance absLFamily_acg
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    AddCommGroup (CechCohomology.absLFamily X K L p i) :=
  (CechCohomology.singCohom (TopCat.of ↑i.V.1) p).isAddCommGroup

end CechCohomology
