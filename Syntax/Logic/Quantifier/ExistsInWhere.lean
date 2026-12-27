module

public meta import Lean
public import Syntax.Logic.Quantifier.ExistsWhere

public meta section

open Lean (Macro explicitBinders)


syntax (name := existsInWhere) "∃" explicitBinders "∈" term "|" term ", " term : term



macro_rules (kind := existsInWhere)
  | `(∃ $x ∈ $domain | $cond, $body) =>
    match x with
    | `(explicitBinders| $xIdent:ident) => `(∃ $x, $xIdent ∈ $domain ∧ $cond ∧ $body)
    | _ => Macro.throwError "expected explicit binders"
