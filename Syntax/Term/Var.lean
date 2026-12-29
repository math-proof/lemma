module
public import Syntax.Term.Expect
public meta section
open Lean


syntax:max (name := varBind)
  "𝕍𝕒𝕣[" ident,+ ":" term "]" "(" term:51 ")" : term

elab_rules (kind := varBind) : term
  | `(𝕍𝕒𝕣[$xs:ident,* : $π]($body)) => do
    let xs := xs.getElems
    let joint ← Lean.Elab.liftMacroM <| Expectation.Macro.mkRestJoint xs
    Expectation.Macro.elabExpect xs body fun lam =>
      `(Expectation.ofRV $π $joint (fun a ↦ ($lam a - Expectation.ofRV $π $joint $lam) ^ 2))

syntax:max (name := varAtGetElem) (priority := high)
  "𝕍𝕒𝕣[" expectSlice ":" term "]" "(" term:51 ")" : term

macro_rules (kind := varAtGetElem)
  | `(𝕍𝕒𝕣[$s:expectSlice : $π]($body)) => do
    let (x, t) ← ExpectSyntax.sliceParts s.raw
    let (c, body') ← ExpectSyntax.expandAtGetElem x t body
    let rhs ← `($x[$t])
    `(let $c := $rhs; 𝕍𝕒𝕣[$c:ident : $π]($body'))
