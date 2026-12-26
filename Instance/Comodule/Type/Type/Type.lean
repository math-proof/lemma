module
public import Class.v1.Atlas.TensorCategories.code.CoalgebraBialgebra
@[expose] public section


instance Coalgebra.regularComodule (R : Type u) (C : Type v)
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    Comodule R C C where
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit_coact := Coalgebra.rTensor_counit_comp_comul
