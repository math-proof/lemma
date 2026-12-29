module
public import Mathlib
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Algebra.Order.Module.Defs
public import Instance.PosSMulStrictMono.Real.Scalar
public import Instance.SMulPosStrictMono.Real.Scalar
public import Theorem.Analysis.Misc.UnitsSystem.Part20
set_option doc.verso.suggestions false


public section
noncomputable section

attribute [local implicit_reducible, instance] UnitsSystem.addCommGroup


namespace UnitsSystem

variable [UnitsSystem]


noncomputable instance Scalar.instIsStrictOrderedModule (d:Dimensions) : IsStrictOrderedModule ℝ (Scalar d) where

end UnitsSystem
