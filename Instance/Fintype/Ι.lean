module
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part2
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

/-- The index set of simples is finite. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [h : HasRegularObject C] : Fintype h.ι := h.fpData.I_fintype

end

end CategoryTheory
