module
public import Mathlib.MeasureTheory.Measure.Prod
public import Def.Macro.MacroMTerm.Syntax
@[expose] public section
open Lean


/-- Replace the head binder of e by its alias when present (`a` / `a t` / `a[t]`).
GetElem `a[t]` becomes app `a₀ t` (via `getElemAsApp`) so RA observation LHS
does not keep GetElem after path unpack (`ℕ → α` has no usable GetElem vs Mathlib `P[X]`). -/
meta def Expectation.Macro.applyAlias (aliases : List (Name × Ident)) (e : Syntax) : MacroM Term := do
  if e.isIdent then
    match aliases.find? (fun p => p.1 == e.getId) with
    | some (_, a) => pure a
    | none => pure ⟨e⟩
  else if e.isOfKind ``Lean.Parser.Term.app then
    let fn := e[0]
    if fn.isIdent then
      match aliases.find? (fun p => p.1 == fn.getId) with
      | some (_, a) => pure ⟨e.setArg 0 a⟩
      | none => pure ⟨e⟩
    else
      pure ⟨e⟩
  else if let some ge := Expectation.Macro.asGetElem e then
    let coll := ge[0]
    if coll.isIdent then
      match aliases.find? (fun p => p.1 == coll.getId) with
      | some (_, a) => Expectation.Macro.getElemAsApp (ge.setArg 0 a)
      | none => Expectation.Macro.getElemAsApp ge
    else
      Expectation.Macro.getElemAsApp ge
  else
    pure ⟨e⟩
