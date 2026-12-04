module
public import Mathlib.Tactic
public import Theorem.SEq.IffSEqS
public import Theorem.SEq.SEq.Type
public import Theorem.SEq.SEq.SEq
public import Theorem.SEq.Eq_CastCongrArg_SymmLeft
public import Theorem.SEq.EqCastCongrArg_Left
public section


theorem Not.HEq.symm
  {α β : Sort u} {a : α} {b : β}
  (h : ¬a ≍ b) :
  ¬b ≍ a :=
  fun h' => h h'.symm
