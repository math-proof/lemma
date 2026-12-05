module
public import Mathlib.Tactic
@[expose] public section


theorem Not.HEq.symm
  {α β : Sort u} {a : α} {b : β}
  (h : ¬a ≍ b) :
  ¬b ≍ a :=
  fun h' => h h'.symm
