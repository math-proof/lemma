module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.Bimodule
open CategoryTheory Category MonoidalCategory MonObj


/--
[Bimodule.actions_commute](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Bimodule.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B : Mon C}
  {M : Bimodule A B} :
-- imply
  M.actLeft ▷ B.X ≫ M.actRight = (α_ A.X M.X B.X).hom ≫ A.X ◁ M.actRight ≫ M.actLeft :=
-- proof
  M.middle_assoc


-- created on 2026-10-23
-- updated on 2026-12-10
