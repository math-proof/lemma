module
public import Def.v1.Atlas.TensorCategories.code.SweedlerConcrete
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- Multiplication on `SweedlerH4 k`, given by bilinearly extending the basis structure
constants `basisMul`. -/
noncomputable instance : Mul (SweedlerH4 k) where
  mul a b := ⟨fun m => ∑ i : Fin 4, ∑ j : Fin 4, a.coeff i * b.coeff j * basisMul i j m⟩

end

end SweedlerH4
