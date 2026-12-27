module
public import Abbrev.v1.Atlas.TensorCategories.code.ExactModuleCriteria
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory LeftModCat Limits in
/-- Proposition 2.10.7 (EGNO): Convenient alias bundling the first criterion for a
module category to be exact, namely exactness of the internal Hom in its second
argument. -/
abbrev Proposition_2_10_7
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M]
    [LeftModuleCategory C M]
    (h : InternalHomExactInSecondVar C M) :
    ExactModuleCategory C M :=
  Proposition_2_10_7_part1 h

end CategoryTheory
