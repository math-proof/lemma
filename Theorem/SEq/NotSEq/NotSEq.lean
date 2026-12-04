module
public import Theorem.SEq.SEq
@[expose] public section


theorem Not.SEq.symm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : ¬SEq a b) :
  ¬SEq b a :=
  fun h' => h h'.symm
