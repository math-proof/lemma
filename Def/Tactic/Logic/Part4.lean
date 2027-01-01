module

public import Mathlib.Tactic
public import Lemma.Bool.Or.Or
public import Lemma.Bool.And.of.And.Imp
public import Lemma.Bool.Imp.is.ImpNotS
public import Lemma.Bool.Imp.Imp
public import Def.Lean.Meta.Expr -- using Lean.Expr.is_Prop
public import Def.Lean.FVarId
public import Syntax.Elab.Tactic.Denote
public meta import Def.Tactic.Logic.Part3

@[expose] public meta section

open Lean Elab.Tactic Meta Parser.Tactic
