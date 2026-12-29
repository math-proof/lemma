module
public import Mathlib.MeasureTheory.Measure.Prod
public import Def.Macro.OptionSyntax.Syntax
@[expose] public section
open Lean


/-- Head binder of an RA term: `a`, `a t`, or `a[t]` ↦ `a`; otherwise none. -/
meta def Expectation.Macro.raHead (e : Syntax) : Option Name :=
  if e.isIdent then
    some e.getId
  else if e.isOfKind ``Lean.Parser.Term.app then
    let fn := e[0]
    if fn.isIdent then some fn.getId else none
  else if let some ge := Expectation.Macro.asGetElem e then
    let coll := ge[0]
    if coll.isIdent then some coll.getId else none
  else
    none
