module
public import Syntax.Term.Expect
public import Def.Macro.MacroMTerm.ArraySyntax
public import Def.Macro.TermElabMExpr.Function_MacroMTerm.Syntax.ArraySyntax
public import Def.Macro.TermElabMExpr.TermElabMExpr.Term.Syntax.ArraySyntax.Term
public meta section


/-- `𝔼[x : π](f x | y = y0)` uses `Expectation.condEval` to evaluate a regular
conditional expectation at the observed value `y0`. The equality specifies a
value at which to evaluate the conditional law, even for a null event.

For joint observations write `| y = y0 ∧ z = z0` or `| (y, z) = (y0, z0)`.
A chain of equalities groups the variables and values in the same right-nested
order, pairing `JointRandomSymbol y (JointRandomSymbol z w)` with `(y0, z0, w0)`.

If scalar elaboration fails on a free sample `u`, `𝔼[x : π](f x + g u | y = y0)`
can elaborate to `fun ω ↦ 𝔼[x : π](f x + g (u ω) | y = y0)`. Only `x` is
integrated and the observation remains `y = y0`. -/
syntax:max "𝔼[" ident,+ ":" term "]" "(" term:51 "|" sepBy1(term:51 "=" term:51, "∧") ")" : term

elab_rules : term
  | `(𝔼[$xs:ident,* : $π]($body | $[$ys:term = $vs:term]∧*)) => do
    let xs := xs.getElems
    let joint ← Lean.Elab.liftMacroM <| Expectation.Macro.mkRestJoint xs
    let cond ← Lean.Elab.liftMacroM <| Expectation.Macro.mkJointTerms (ys.map (·.raw))
    let value ← vs.pop.foldrM (fun v tail => `(($v, $tail))) vs.back!
    let stx ← `(𝔼[$[$xs:ident],* : $π]($body | $[$ys:term = $vs:term]∧*))
    Expectation.Macro.elabExpectOrLift π xs body stx
      (Expectation.Macro.elabExpect xs body fun lam => `(Expectation.condEval $π $joint $cond $lam $value))

/-- `𝔼[x[i] : π](f x[i] | y = y0)` binds the indexed variable in the body
and passes the observations unchanged to the fixed-value binder. -/
syntax:max (name := expectAtGetElemCond) (priority := high)
  "𝔼[" expectSlice ":" term "]" "(" term:51 "|" sepBy1(term:51 "=" term:51, "∧") ")" : term

macro_rules (kind := expectAtGetElemCond)
  | `(𝔼[$s:expectSlice : $π]($body | $[$ys:term = $vs:term]∧*)) => do
    let (x, t) ← ExpectSyntax.sliceParts s.raw
    let (c, body') ← ExpectSyntax.expandAtGetElem x t body
    let rhs ← `($x[$t])
    `(let $c := $rhs; 𝔼[$c:ident : $π]($body' | $[$ys:term = $vs:term]∧*))
