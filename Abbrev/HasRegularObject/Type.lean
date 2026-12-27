module
public import Class.CategoryTheory.HasRegularObject.Type.Category.MonoidalCategory
@[expose] public section


namespace CategoryTheory

/-- The index set of simples in a category equipped with a regular object. -/
abbrev HasRegularObject.ι {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [h : HasRegularObject C] := h.fpData.I

end CategoryTheory
