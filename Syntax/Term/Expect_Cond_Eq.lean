module
public import Syntax.Term.Expect
public import Def.TSyntax.MacroMTerm
public import Def.Macro.MacroMTerm.ArrayBool.Term.Term.ArraySyntax
public import Def.Macro.TermElabMListProdNameIdent.ArraySyntax
public import Def.Macro.MacroMTerm.Term.ListProdNameIdent
public import Def.Macro.Ident.Name.ArraySyntax
public import Def.Macro.MacroMSyntax.Syntax.ListProdNameIdent
public import Def.Macro.TermElabMArrayBool.Syntax.ArraySyntax
public meta section
open Lean


/-- `𝔼[x : π | y](f x y | r = r0)` uses `Expectation.partialRV_cond` to
integrate out `x` at the observation `r = r0` while leaving `y` free.
Both binder lists accept multiple identifiers. For a joint observation use
one equality, as in `| (r, s) = (r0, s0)`. -/
syntax:max "𝔼[" ident,+ ":" expectMeasure "|" ident,+ "]" "(" term:51 "|" term:max "=" term:51 ")" : term

elab_rules : term
  | `(𝔼[$xs:ident,* : $π:expectMeasure | $ys,*]($body | $r:term = $r0)) => do
    let π ← Lean.Elab.liftMacroM π.measure
    let xs := xs.getElems
    let ys := ys.getElems
    -- Same alias threading as `elabExpect` (partial forms previously skipped `desugarProbRA`).
    let aliases ← Expectation.Macro.mkOuterAliases (xs ++ ys)
    let body' ← Lean.Elab.liftMacroM <| Expectation.Macro.desugarProbRA aliases body
    let maskX ← Expectation.Macro.rebindMask xs body'
    let maskY ← Expectation.Macro.rebindMask ys body'
    let integ ← Lean.Elab.liftMacroM <| Expectation.Macro.mkRestJoint xs
    let free ← Lean.Elab.liftMacroM <| Expectation.Macro.mkRestJoint ys
    let nestX := Expectation.Macro.nestBinder xs `«integ»
    let nestY := Expectation.Macro.nestBinder ys `«rest»
    let bodyY ← Lean.Elab.liftMacroM <| Expectation.Macro.unpackRest ys nestY ⟨body'⟩ maskY
    let bodyXY ← Lean.Elab.liftMacroM <| Expectation.Macro.unpackRest xs nestX bodyY maskX
    let lam ← if maskX.any id then
        if maskY.any id then `(fun $nestX $nestY ↦ $bodyXY) else `(fun $nestX _ ↦ $bodyXY)
      else
        if maskY.any id then `(fun _ $nestY ↦ $bodyXY) else `(fun _ _ ↦ $bodyXY)
    let core ← `(Expectation.partialRV_cond $π $integ $free $r $lam $r0)
    let wrapped ← Lean.Elab.liftMacroM <| Expectation.Macro.wrapAliases aliases core
    Lean.Elab.Term.elabTerm wrapped none

/-- `𝔼[x[i] : π | y](f x[i] y | r = r0)` integrates the indexed variable
while preserving the free binders and the observation. -/
syntax:max (name := expectAtGetElemPartialCond) (priority := high)
  "𝔼[" expectSlice ":" expectMeasure "|" ident,+ "]" "(" term:51 "|" term:max "=" term:51 ")" : term

macro_rules (kind := expectAtGetElemPartialCond)
  | `(𝔼[$s:expectSlice : $π:expectMeasure | $ys,*]($body | $r:term = $r0)) => do
    let (x, t) ← ExpectSyntax.sliceParts s.raw
    let (c, body') ← ExpectSyntax.expandAtGetElem x t body
    let rhs ← `($x[$t])
    `(let $c := $rhs; 𝔼[$c:ident : $π | $ys,*]($body' | $r = $r0))
