module
public import Theorem.v1.Atlas.TensorCategories.code.VecInstances.Part2
@[expose] public section


namespace VecInstances

section

variable (k : Type u) [Field k]

/-- `Vec k` is locally finite (Definition 1.12.1): finite-dimensional hom-spaces and
finite-length objects. -/
noncomputable instance locallyFiniteCategory_vec :
    TensorCategories.LocallyFiniteCategory k (Vec k) where
  homFinite := fun _ _ => inferInstance
  hasFiniteLength := hasFiniteLength_vec k

end

end VecInstances
