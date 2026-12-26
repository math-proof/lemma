module
public import Def.v1.Atlas.TensorCategories.code.VecInstances.Part2
@[expose] public section


namespace VecInstances

section

variable (k : Type u) [Field k]

/-- `Vec k` is a tensor category in the sense of Definition 1.12.3: a multitensor
category whose unit-endomorphism algebra is `k`. -/
instance tensorCategory_vec :
    TensorCategories.TensorCategory k (Vec k) where
  homFinite := fun _ _ => inferInstance
  hasFiniteLength := hasFiniteLength_vec k
  endUnit_iso_k := ⟨endUnitAlgEquiv k⟩

end

end VecInstances
