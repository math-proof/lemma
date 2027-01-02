module
public import Def.CategoryTheory.RightModObj_OTimes.Type
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory MonObj LeftModCat in
/-- The free right A-module on an object X : C, namely X ⊗ A with the action coming
from multiplication on the right factor. -/
def FreeRightModule.{v, u} {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}
    [MonObj A] (X : C) : RightMod_ (A := A) where
  X := X ⊗ A
  mod := freeRightModuleObj X

end CategoryTheory
