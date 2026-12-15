module

public import Def.Lean.Meta.Expr
public import Def.Lean.Expr.Singleton
public import Def.Lean.Expr.Part5
public import Inductive.Lean.LeanFunctionName.LeanOperatornameName.LeanTypeclassName.LeanLemmaName.LeanMethodNameNat.LeanPropertyName

@[expose] public section
open Lean.Meta
open Lean (Name Json Level BinderInfo getMCtx)
set_option linter.unusedVariables false


namespace Lean

open ExprWithAttr


def ExprWithAttr.func : ExprWithAttr → Func
  | LeanFunction name =>
    let name := name.getLast.toString
    ⟨75, name, "\\" ++ name⟩
  | LeanOperatorname name =>
    let name := name.getLast.toString
    ⟨
      75,
      name,
      "\\operatorname{%s}".format name.escape_specials
    ⟩
  | LeanTypeclass name =>
    let name := name.getLast.toString
    ⟨
      75,
      name,
      "\\text{\\color{#708}%s}".format name.escape_specials
    ⟩
  | LeanLemma name =>
    let name := name.getLast.toString
    ⟨75, "⋯", "\\cdots"⟩
  | LeanMethod name idx =>
    let name := name.getLast.toString
    ⟨75, s!"%s.{name} %s", s!"%s.{name.escape_specials}\\ %s"⟩
  | LeanProperty name =>
    let name := name.getLast.toString
    ⟨81, s!".{name}", s!".{name.escape_specials}"⟩


def ExprWithAttr.name : ExprWithAttr → Name
  | LeanFunction name
  | LeanOperatorname name
  | LeanTypeclass name
  | LeanLemma name
  | LeanMethod name idx
  | LeanProperty name => name


def ExprWithAttr.isProp : ExprWithAttr → Bool
  | .LeanProperty `IsConstant.is_constant => true
  | _ => false


end Lean


