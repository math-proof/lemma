module
public import Class.RightComodule.Type.Type.Type.CommSemiring.AddCommMonoid.Module.Coalgebra.AddCommMonoid.Module
@[expose] public section


abbrev RightComodule_def_1_20_2 (R : Type u) (C : Type v) (M : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] :=
  RightComodule R C M

abbrev LeftComodule_def_1_20_2 (R : Type u) (C : Type v) (M : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] :=
  Comodule R C M

abbrev Definition_1_20_2 (R : Type u) (C : Type v) (M : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] :=
  Comodule R C M
