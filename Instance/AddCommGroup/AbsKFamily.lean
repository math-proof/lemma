module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part9
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
namespace CechCohomology

/-- Additive group structure on each fibre of `absKFamily`. -/
noncomputable instance absKFamily_acg
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    AddCommGroup (CechCohomology.absKFamily X K L p i) :=
  (CechCohomology.singCohom (TopCat.of ↑i.U.1) p).isAddCommGroup

end CechCohomology
