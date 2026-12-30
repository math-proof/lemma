module
public import Def.v1.Atlas.TensorCategories.code.VecInstances.Part2
@[expose] public section


namespace VecInstances

/-- Convenient alias for Definition 1.12.3: the canonical isomorphism
`End(𝟙_ Vec_k) ≅ k`. -/
noncomputable abbrev def_1_12_3_endUnit_iso (k : Type u) [Field k] :=
  endUnitAlgEquiv k

end VecInstances
