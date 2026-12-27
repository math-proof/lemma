module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part10
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CurveTheory
public import Instance.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv.Part2
public import Structure.ArithmeticGeometry.Thm19_2.SmProjCurve.Scheme.ToScheme_SpecOf.IsIntegralToScheme.IsProperStructureMorphism.SmoothOfRelativeDimension1StructureMorphism
public import Structure.ArithmeticGeometry.Thm19_2.SmProjCurve.Hom.ToScheme.EqGgToSchemeHom_StructureMorphism
@[expose] public section


namespace ArithmeticGeometry.Thm19_2

section

variable (k : Type u) [Field k] [PerfectField k]

open AlgebraicGeometry CategoryTheory in
instance SmProjCurve.categoryInstance : Category (SmProjCurve k) where
  Hom C₁ C₂ := SmProjCurve.Hom k C₁ C₂
  id C := ⟨𝟙 C.toScheme, by simp⟩
  comp f g := ⟨f.toSchemeHom ≫ g.toSchemeHom, by
    rw [Category.assoc, g.over_spec, f.over_spec]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp [Category.assoc]

end

end ArithmeticGeometry.Thm19_2
