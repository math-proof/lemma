module
public import Def.v1.Atlas.NumberTheoryI.code.Adeles.Part9
@[expose] public section


namespace NumberField.Adeles

noncomputable abbrev restrictedProductAwayFrom {K : Type*} [Field K] [NumberField K]
    (w : Place K) : Type _ :=
  RestrictedProduct
    (fun (v : {v : Place K // v ≠ w}) => placeCompletion v.val)
    (fun (v : {v : Place K // v ≠ w}) => placeIntegerSet v.val)
    Filter.cofinite

end NumberField.Adeles
