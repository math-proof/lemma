module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section35.Part11
public import Instance.v1.Atlas.AlgebraicTopologyI.code.Section35.Part4
open Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
/-- `relFamily` together with `relBond` is a directed system. -/
noncomputable instance CechCohomology.relBond_dirSys
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ) :
    DirectedSystem (CechCohomology.relFamily X K L p)
      fun i j h => CechCohomology.relBond X K L p i j h :=
  CechCohomology.relCechFam_directedSystem_axioms p
