module
public import Instance.AddCommGroup.ComoduleExt1
@[expose] public section


namespace EGNO.Prop1271

section

variable {k : Type u} {C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- `k`-module structure on `ComoduleExt1 g h` transported from the quotient module. -/
noncomputable instance ComoduleExt1.instModule {g h : C} :
    Module k (ComoduleExt1 (k := k) g h) :=
  Equiv.module k
    ({ ext1EquivSkewQuot (k := k) with
      map_add' := fun x y => (ext1EquivSkewQuot (k := k)).right_inv _ })

end

end EGNO.Prop1271

noncomputable section

section ComoduleExt

variable {k : Type u} {C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- `k`-module structure on `ComoduleExt1` transported from the reduced skew-primitive quotient. -/
noncomputable instance ComoduleExt1.instModule {g h : C} :
    Module k (ComoduleExt1 (k := k) g h) :=
  Equiv.module k
    ({ ext1EquivSkewQuot (k := k) with
      map_add' := fun x y => (ext1EquivSkewQuot (k := k)).right_inv _ })

end ComoduleExt
