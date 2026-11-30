module

public import Class.Analysis.SpecialFunctions.Trigonometric
public import Def.Data.Vector.Functions

/-!
# Pointwise `Sin` and `Cos` on `Fin n → α`

The function view of `Sin` / `Cos (List.Vector α n)` (`Instance.Data.Vector.Functions`): the
trigonometric function is applied entrywise.
-/

@[expose] public section

/-- `sin` of a function is the entrywise sine. -/
instance instSinFinFun {n : ℕ} {α : Type u} [Sin α] : Sin (Fin n → α) where
  sin a := Function.sin a

/-- `cos` of a function is the entrywise cosine. -/
instance instCosFinFun {n : ℕ} {α : Type u} [Cos α] : Cos (Fin n → α) where
  cos a := Function.cos a
