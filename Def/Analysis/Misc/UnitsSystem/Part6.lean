module
public import Mathlib
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Algebra.Order.Module.Defs
public import Instance.PosSMulStrictMono.Real.Scalar
public import Instance.SMulPosStrictMono.Real.Scalar
public import Instance.IsStrictOrderedModule.Real.Scalar
set_option doc.verso.suggestions false


@[expose] public section

attribute [local implicit_reducible, instance] UnitsSystem.addCommGroup


namespace UnitsSystem

variable [UnitsSystem]

-- TODO: add in some `gcongr` lemmas for this order

/-- The standard unit of {lean}`Scalar d` is the quantity whose data {name}`Scalar.val` is equal to {lean (type := "ℝ")}`1`. -/
def StandardUnit (d:Dimensions) : Scalar d := ⟨ 1 ⟩

end UnitsSystem
