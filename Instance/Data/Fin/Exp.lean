module

public import Mathlib.Tactic
public import Class.Analysis.SpecialFunctions.Exponential

/-!
# Pointwise `Exp` on functions `ι → α`

The function view of `Exp (List.Vector α n)` (`Instance.Data.Vector.Functions`): the exponential is
applied entrywise.
-/

@[expose] public section

/-- `exp` of a function is the entrywise exponential. -/
instance instExpPi {ι : Type*} {α : Type u} [Exp α] : Exp (ι → α) where
  exp a := fun i => Exp.exp (a i)
  exp_add x y := by
    funext i
    exact Exp.exp_add (x i) (y i)
  exp_zero := by
    funext i
    exact Exp.exp_zero
  exp_neg x := by
    funext i
    exact Exp.exp_neg (x i)
