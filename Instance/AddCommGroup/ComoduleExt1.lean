module
public import Def.v1.Atlas.TensorCategories.code.Proposition_1_27_1.Part4
public import Def.v1.Atlas.TensorCategories.code.SkewPrimitiveCategorical.Part5
@[expose] public section


namespace EGNO.Prop1271

section

variable {k : Type u} {C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Additive group structure on `ComoduleExt1 g h` transported from the quotient module. -/
noncomputable instance ComoduleExt1.instAddCommGroup {g h : C} :
    AddCommGroup (ComoduleExt1 (k := k) g h) :=
  (ext1EquivSkewQuot (k := k)).addCommGroup

end

end EGNO.Prop1271

noncomputable section

section ComoduleExt

variable {k : Type u} {C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Additive group structure on `ComoduleExt1` transported from the reduced skew-primitive
quotient. -/
noncomputable instance ComoduleExt1.instAddCommGroup {g h : C} :
    AddCommGroup (ComoduleExt1 (k := k) g h) :=
  (ext1EquivSkewQuot (k := k)).addCommGroup

end ComoduleExt
