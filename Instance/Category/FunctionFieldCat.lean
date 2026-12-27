module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part10
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CurveTheory
public import Instance.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv
public import Structure.ArithmeticGeometry.Thm19_2.FunctionFieldCat.Hom.FunctionCarrierS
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
