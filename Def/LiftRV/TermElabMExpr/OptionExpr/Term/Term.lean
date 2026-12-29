module
public import Def.LiftRV.ArrayIdent.ArrayIdent.Syntax
public import Def.LiftRV.MetaMOptionBool.Expr.Expr
@[expose] public section
open MeasureTheory
open Lean
open Lean Elab Term Meta in


meta def LiftRV.lift (μ x : Term) (expectedType? : Option Expr) : TermElabM Expr := withFreshMacroScope do
  let μe ← Lean.Elab.Term.elabTerm μ none
  let μty ← whnf (← instantiateMVars (← inferType μe))
  unless μty.isAppOfArity ``MeasureTheory.Measure 2 do throwError "rv%: {μe} is not a measure"
  let Ω := μty.appFn!.appArg!
  -- `proc` marks a time-indexed family.
  let mut binds : Array (Ident × Bool) := #[]
  for id in LiftRV.idents x do
    let some (fv, []) ← resolveLocalName id.getId | continue
    let ty ← instantiateMVars (← inferType fv)
    if let some proc ← LiftRV.kind Ω ty then
      binds := binds.push (id, proc)
  if binds.isEmpty then throwError "rv%: no random variable on {Ω} to lift in {x}"
  let mut body : Term := x
  for (id, proc) in binds.reverse do
    body ← if proc then `(let $id := fun k ↦ $id k ω; $body)
      else `(let $id := $id ω; $body)
  let e ← Lean.Elab.Term.elabTerm (← `(fun (ω : $(← exprToSyntax Ω)) ↦ $body)) expectedType?
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let e ← lambdaBoundedTelescope e 1 fun xs b => do
    let mut b := b
    for _ in binds do
      match b with
      | .letE _ _ v b' _ => b := b'.instantiateBetaRevRange 0 1 #[v]
      | _ => throwError "rv%: unexpected elaboration result {b}"
    mkLambdaFVars xs b
  match e with
  | .lam _ t b bi => return .lam `ω t b bi
  | e => return e
