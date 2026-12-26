module
public import Instance.RigidCategory.Vec
public import Theorem.v1.Atlas.TensorCategories.code.VecInstances.Part2
@[expose] public section


namespace VecInstances

section

variable (k : Type u) [Field k]

/-- `Vec k` is a multitensor category in the sense of Definition 1.12.3. -/
noncomputable instance multitensorCategory_vec :
    TensorCategories.MultitensorCategory k (Vec k) where
  homFinite := fun _ _ => inferInstance
  hasFiniteLength := hasFiniteLength_vec k

end

end VecInstances
