module
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part2
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

/-- The index set of simples is nonempty. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [h : HasRegularObject C] : Nonempty h.ι := h.fpData.I_nonempty

end

end CategoryTheory
