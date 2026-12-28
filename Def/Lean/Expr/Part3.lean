module

public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.UnaryPrefix.Func
public import Def.UnaryPrefix.Bool
public import Structure.UnaryPostfix.Name

@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)
set_option linter.unusedVariables false


def UnaryPostfix.func: UnaryPostfix → Func
  | ⟨name⟩ =>
    match name with
    | `Inv.inv => ⟨2048, "⁻¹", "^{-1}"⟩  -- https://github.com/leanprover/lean4/blob/v4.23.0/src/Init/Notation.lean#L295
    | _ => panic! s!"UnaryPostfix.func : unknown operator {name}"


