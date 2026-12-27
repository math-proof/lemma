module
public import Structure.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv.Part2
@[expose] public section


namespace ArithmeticGeometry.Thm19_2

section

variable (k : Type u) [Field k] [PerfectField k]

open AlgebraicGeometry CategoryTheory in
instance : Category (FunctionFieldCat k) where
  Hom F₁ F₂ := FunctionFieldCat.Hom k F₁ F₂
  id F := ⟨AlgHom.id k F.carrier⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom⟩

end

end ArithmeticGeometry.Thm19_2
