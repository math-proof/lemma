module
public import Def.Logic.SEq

@[expose] public section

@[symm]
public theorem SEq.symm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : SEq a b) :
  SEq b a :=
  ⟨h.1.symm, h.2.symm⟩
