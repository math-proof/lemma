module
public import Class.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part4
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

/-- Local endomorphism rings of projectives imply the projective cover minimality
condition for all simple targets. -/
instance (priority := 100) hasProjectiveCoversOfSimples_of_localEnd
    (C : Type u) [Category.{v} C] [Abelian C] [HasLocalEndomorphismRings C] :
    HasProjectiveCoversOfSimples C where
  endo_isIso_of_comp_epi_eq := by
    intro P X _ _ π _ f hf
    haveI : IsLocalRing (End P) := HasLocalEndomorphismRings.isLocalRing_end P
    exact endo_isIso_of_comp_epi_eq_of_localEnd π (End.of f) hf

end

end CategoryTheory
