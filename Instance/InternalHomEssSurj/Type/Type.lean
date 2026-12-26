module
public import Def.v1.Atlas.TensorCategories.code.InternalHomEssSurjInstance.Part2
@[expose] public section


namespace CategoryTheory.InternalHomEssSurjInst

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Essential surjectivity of the unit internal Hom functor: every right `𝟙_ C`-module is
isomorphic to one in the image of `unitInternalHomFunctor'`. -/
noncomputable instance unitInternalHomEssSurj' :
    InternalHomEssSurj C C where
  essSurj := Functor.EssSurj.mk (fun L =>
    ⟨L.X, ⟨rightModUnitIso' C L⟩⟩)

end

end CategoryTheory.InternalHomEssSurjInst
