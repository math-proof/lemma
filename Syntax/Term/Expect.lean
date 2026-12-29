module
public import Def.ExpectSyntax.MacroMProdTSyntax_Term.Syntax
public import Def.ExpectSyntax.MacroMProdIdentTerm.Term.Term.TSyntax
public import Def.TSyntax.MacroMTerm
public import Def.Macro.TermElabMOptionExpr.Term.Term.Ident
public import Def.Macro.TermElabMExpr.TermElabMExpr.Term.Syntax.ArraySyntax.Term
public import Def.Macro.TermElabMExpr.Function_MacroMTerm.Syntax.ArraySyntax
public meta section
open Lean


/-! ### Expectation binders

In `𝔼[x : π | y](body)` the brackets specify the integrated variable `x`, the measure
`π` and the optional free variable `y`. Each list of identifiers is grouped from
the right using `JointRandomSymbol`. A single indexed variable `x[i]` can replace
the integrated list. The `Expect_Cond_*` modules add conditioning after `|` in
the parentheses, corresponding to `given` in Python's `Expectation`.
-/

/-- `𝔼[x : π](f x)` integrates `f` against the law of `x` using `Expectation.ofRV`.
With several binders, `𝔼[x, y : π](f x y)` uses their joint law. Nested expectations
integrate against the product of the marginals, which can give a different result.

`Expectation.asRV` leaves ordinary random variables unchanged and reads a process
`ℕ → Ω → α` as a random path `Ω → (ℕ → α)`. For a single process binder and a
measure on `α`, `elabKernelExpect` first tries sampling one action, so `a[t]`
in the body reads that action.

Inside the body, `x` denotes the sampled value.
If scalar elaboration fails because `y` is a free random variable used as a sample,
`𝔼[x : π](f x + g y)` can elaborate to `fun ω ↦ 𝔼[x : π](f x + g (y ω))`. -/
syntax:max "𝔼[" ident,+ ":" term "]" "(" term:51 ")" : term

elab_rules : term
  | `(𝔼[$xs:ident,* : $π]($body)) => do
    let elems := xs.getElems
    if elems.size = 1 then
      if let some e ← Expectation.Macro.elabKernelExpect ⟨elems[0]!⟩ π ⟨body⟩ then
        return e
    let xs := elems
    let joint ← Lean.Elab.liftMacroM <| Expectation.Macro.mkRestJoint xs
    let stx ← `(𝔼[$[$xs:ident],* : $π]($body))
    Expectation.Macro.elabExpectOrLift π xs body stx
      (Expectation.Macro.elabExpect xs body fun lam => `(Expectation.ofRV $π $joint $lam))

/-- `𝔼[x : π | y]((x + y)^2)` integrates out `x` and leaves `y` free.
The result is a random variable built by `Expectation.partialRV`. Each side can
list several identifiers, as in `𝔼[x, z : π | y, w](f x z y w)`.
The body can use both integrated and free samples in nested expectations. -/
syntax:max "𝔼[" ident,+ ":" expectMeasure "|" ident,+ "]" "(" term:51 ")" : term

elab_rules : term
  | `(𝔼[$xs:ident,* : $π:expectMeasure | $ys,*]($body)) => do
    let π ← Lean.Elab.liftMacroM π.measure
    let xs := xs.getElems
    let ys := ys.getElems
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
    let core ← `(Expectation.partialRV $π $integ $free $lam)
    let wrapped ← Lean.Elab.liftMacroM <| Expectation.Macro.wrapAliases aliases core
    Lean.Elab.Term.elabTerm wrapped none

/-- Binder piece `x[i]` for integrate-slot GetElem forms. -/
syntax expectSlice := ident noWs "[" withoutPosition(term) "]"

/-- Integrate binder that is a GetElem slice `x[i]` (same spirit as `∑ x[t], …`).
High priority so `𝔼[x[i]: π](…)` is not read as `ident,+`. -/
syntax:max (name := expectAtGetElem) (priority := high)
  "𝔼[" expectSlice ":" term "]" "(" term:51 ")" : term

macro_rules (kind := expectAtGetElem)
  | `(𝔼[$s:expectSlice : $π]($body)) => do
    let (x, t) ← ExpectSyntax.sliceParts s.raw
    let (c, body') ← ExpectSyntax.expandAtGetElem x t body
    let rhs ← `($x[$t])
    `(let $c := $rhs; 𝔼[$c:ident : $π]($body'))

/-- `𝔼[x[i] : π | y](x[i] + y)` binds the indexed variable to a fresh name
and uses the partial expectation binder with `y` free. -/
syntax:max (name := expectAtGetElemPartial) (priority := high)
  "𝔼[" expectSlice ":" expectMeasure "|" ident,+ "]" "(" term:51 ")" : term

macro_rules (kind := expectAtGetElemPartial)
  | `(𝔼[$s:expectSlice : $π:expectMeasure | $ys,*]($body)) => do
    let (x, t) ← ExpectSyntax.sliceParts s.raw
    let (c, body') ← ExpectSyntax.expandAtGetElem x t body
    let rhs ← `($x[$t])
    `(let $c := $rhs; 𝔼[$c:ident : $π | $ys,*]($body'))
