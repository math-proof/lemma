module
public import Def.MacroMTSyntax.ArrayTSyntax
public import Def.MacroMTSyntax.Nat.Nat.TSyntax
@[expose] public section
open Lean in


/-- `fun` over binders: single binder stays a plain `fun x` / `fun (x : T)`;
multiple binders use one packed variable with product type + `let` projections
(avoids match-pattern metavariable errors on bare slots). -/
meta def mkRangeFun (binders : Array (TSyntax `ident × Option (TSyntax `term)))
    (e : TSyntax `term) : MacroM (TSyntax `term) := do
  if h : binders.size = 1 then
    let (x, ty?) := binders[0]
    match ty? with
    | some ty => `(fun ($x:ident : $ty) ↦ $e)
    | none => `(fun $x:ident ↦ $e)
  else
    let tys ← binders.mapM fun
      | (_, some ty) => pure ty
      | (_, none) => `(_)
    let tyProd ← mkProdTy tys
    -- Hygienic pack binder (Macro.addMacroScope): bare mkIdent `x shadows user binder x.
    let x : TSyntax `ident := mkIdent (← Macro.addMacroScope `_supPack)
    let n := binders.size
    let mut body := e
    -- bind from last to first; body uses binder names via lets
    for i in (List.range n).reverse do
      let (name, _) := binders[i]!
      let proj ← mkSupProj x n i
      body ← `(let $name:ident := $proj; $body)
    `(fun ($x:ident : $tyProd) ↦ $body)
