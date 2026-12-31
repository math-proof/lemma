module
public import Class.Data.List.List
public import Syntax.Macro.Term.IsConstant


/-!
# Pointwise `IsConstant` for `Fin n → α`

A function `v : Fin n → α` is constant when all its entries agree, mirroring the `List` and
`List.Vector` instances, so that `v is constant` elaborates for `v : Fin n → α`.
-/

@[expose] public section

instance {n : ℕ} {α : Type u} : IsConstant (Fin n → α) where
  is_constant v := ∀ i j, v i = v j
