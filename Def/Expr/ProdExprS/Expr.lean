module
public import Def.Expr.Expr
@[expose] public section
open Lean


def Expr.is.mt (type value : Expr) : Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let ⟨us, lhs, rhs⟩ := type.decomposeIff
  let newType := (Expr.const `Iff us).mkApp [lhs.Not, rhs.Not]
  let args := ((List.range binders.length).map fun i => .bvar i).reverse
  let h := value.mkApp args
  let newValue := (Expr.const `Iff.not us).mkApp [lhs, rhs, h]
  let telescope := fun lam body =>
    binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
  (newType, newValue).map (telescope Expr.forallE) (telescope .lam)
