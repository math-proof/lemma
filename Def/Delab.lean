module
public import Syntax.Elab.Term.Grad
public import Def.GradSugar.OptionTerm.Term.Ident
@[expose] public section


meta section
open Lean PrettyPrinter Delaborator SubExpr in
/-- Infoview: `gradient (fun x ↦ body) p` as `∇[x] body` (or `∇[x = p] body` when the
evaluation point is not the bound variable); `gradient f p` as `∇[x] f x`. -/
@[app_delab gradient]
meta def delabGradient : Delab := whenNotPPOption getPPExplicit do
  let e := (← getExpr).consumeMData
  let args := e.getAppArgs
  guard <| args.size ≥ 2
  let f := args[args.size - 2]!
  let p := args[args.size - 1]!
  if f.isLambda then
    let x := f.bindingName!
    let bound ← if p.isFVar then
      match (← getLCtx).find? p.fvarId! with
      | some d => pure (d.userName.eraseMacroScopes == x.eraseMacroScopes)
      | none => pure true
    else pure false
    descend f 0 do
      withBindingBodyUnusedName fun n => do
        let body ← delab
        let xid : TSyntax `ident := ⟨n⟩
        if bound then
          `(∇[$xid] $body)
        else
          descend p 1 do
            let p' ← delab
            `(∇[$xid = $p'] $body)
  else
    let xid : TSyntax `ident := if p.isFVar then mkIdent p.fvarId!.name else mkIdent `x
    descend f 0 do
      let fn ← delab
      descend p 1 do
        `(∇[$xid] $fn $xid)
end

meta section
open Lean PrettyPrinter Delaborator SubExpr in


/-- Infoview: collapse the componentwise expansion `fun j ↦ ∇[x] body j` back to the
vector-valued notation `∇[x] body`; likewise for `∇[x = p]`. Other lambdas keep the
built-in rendering. -/
@[delab lam]
meta def delabGradientVector : Delab := whenNotPPOption getPPExplicit do
  let stx ← delabLam
  match stx with
  | `(fun $j:ident ↦ ∇[$x:ident] $body) =>
    match GradSugar.etaGradientBody j body with
    | some body =>
      match body with
      | `(Function.softmax $arg) => `(∇[$x] ($arg).$(mkIdent `softmax))
      | _ => `(∇[$x] $body)
    | none => pure stx
  | `(fun $j:ident ↦ ∇[$x:ident = $p] $body) =>
    match GradSugar.etaGradientBody j body with
    | some body =>
      match body with
      | `(Function.softmax $arg) => `(∇[$x = $p] ($arg).$(mkIdent `softmax))
      | _ => `(∇[$x = $p] $body)
    | none => pure stx
  | _ => pure stx
end
