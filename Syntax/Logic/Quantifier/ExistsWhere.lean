module

public meta import Lean
public import Syntax.Logic.Quantifier.ForallInWhere

public meta section

open Lean (Macro explicitBinders)


syntax (name := existsWhere) "∃" explicitBinders "|" term ", " term : term



macro_rules (kind := existsWhere)
  | `(∃ $x | $cond, $body) => `(∃ $x, $cond ∧ $body)
