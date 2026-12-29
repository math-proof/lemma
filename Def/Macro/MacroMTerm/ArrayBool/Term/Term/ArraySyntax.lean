module
public import Def.Macro.Syntax.Syntax.Syntax.Name
@[expose] public section
open Lean


/-- Unpack a right-nested product by substituting each binder in `body` (`y ↦ nest.1`),
so the elaborated expectation term has no `let`.
`rebind[i] = false` skips that binder (the body keeps the outer local). -/
meta partial def Expectation.Macro.unpackRest
    (ys : Array Syntax) (nest : Term) (body : Term) (rebind : Array Bool) : MacroM Term := do
  let bind (y : Ident) (rhs : Term) (body : Term) : MacroM Term :=
    pure ⟨Expectation.Macro.substIdent y.getId rhs body⟩
  match ys.toList, rebind.toList with
  | [], _ => pure body
  | [y], r :: _ =>
    if r then
      bind ⟨y⟩ nest body
    else
      pure body
  | y :: rest, r :: rs =>
    let nest2 ← `(Prod.snd $nest)
    let body' ← Expectation.Macro.unpackRest rest.toArray nest2 body rs.toArray
    if r then
      bind ⟨y⟩ (← `(Prod.fst $nest)) body'
    else
      pure body'
  | _, [] => Macro.throwError "𝔼 binder unpack: rebind mask shorter than the binder list"
