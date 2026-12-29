module
public import Structure.RingInvolution.RingAntiHom.All_EqToFunToFun
@[expose] public section


namespace RingInvolution

section

variable {R : Type*} [Ring R]

/-- `RingInvolution R` is a `FunLike` type: it coerces to its underlying function and the
coercion is injective. -/
instance : FunLike (RingInvolution R) R R where
  coe φ := φ.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _, _, _⟩, _⟩ := f
    obtain ⟨⟨_, _, _, _⟩, _⟩ := g
    congr

end

end RingInvolution
