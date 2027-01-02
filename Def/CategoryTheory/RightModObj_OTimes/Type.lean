module
public import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategories.Part3
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory MonObj LeftModCat in
/-- Right A-module structure on X ⊗ A obtained by tensoring on the left by X with the
right regular A-module. -/
def freeRightModuleObj.{v, u} {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}
    [MonObj A] (X : C) : RightModObj A (X ⊗ A) :=
  RightMod_.tensorModObj X (RightMod_.regular A)

end CategoryTheory
