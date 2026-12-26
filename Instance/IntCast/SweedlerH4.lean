module
public import Structure.v1.Atlas.TensorCategories.code.SweedlerConcrete
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- The integer cast into `SweedlerH4 k`, sending `n` to `n · e₀`. -/
noncomputable instance : IntCast (SweedlerH4 k) where
  intCast n := ⟨fun i => if i = 0 then (n : k) else 0⟩

end

end SweedlerH4
