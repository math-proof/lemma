module
public import Structure.v1.Atlas.TensorCategories.code.SweedlerConcrete
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- The unit element of `SweedlerH4 k`, the basis vector `e₀`. -/
noncomputable instance : One (SweedlerH4 k) where
  one := ⟨fun i => if i = 0 then 1 else 0⟩

end

end SweedlerH4
