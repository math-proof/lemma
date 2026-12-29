module
public import Mathlib.MeasureTheory.Measure.Prod
public import Def.ExpectSyntax.OptionSyntax.Syntax
@[expose] public section
open Lean


/-- Replace `x[t]` / `x t` in `body` by fresh `c`. -/
meta def ExpectSyntax.expandAtGetElem (x : TSyntax `ident) (t : Term) (body : Term) :
    MacroM (Ident × Term) := do
  let c := mkIdent (← Macro.addMacroScope `c)
  let rec go (s : Syntax) : StateM Bool Syntax := do
    match ExpectSyntax.asGetElem s with
    | some ge =>
      let coll := ge[0]
      let idx := ge[2]
      if coll.isIdent && coll.getId == x.getId && idx.structEq t.raw then
        set true
        return c.raw
      else
        match s with
        | .node info kind args => return .node info kind (← args.mapM go)
        | s => return s
    | none =>
      match s with
      | .node info kind args =>
        if kind == ``Lean.Parser.Term.app && args.size == 2 then
          let fn := args[0]!
          let argStx := args[1]!
          if fn.isIdent && fn.getId == x.getId && argStx.getNumArgs == 1 && argStx[0].structEq t.raw then
            set true
            return c.raw
          else
            return .node info kind (← args.mapM go)
        else
          return .node info kind (← args.mapM go)
      | s => return s
  let (body', found) := (go body.raw).run false
  if !found then
    Macro.throwError s!"'…[{x.getId}[_]: …](…)': the body does not contain '{x.getId}[_]' / '{x.getId} _' at the given index"
  pure (c, ⟨body'⟩)
