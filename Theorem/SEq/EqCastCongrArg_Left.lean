module
public import Def.Logic.SEq
@[expose] public section


theorem SEq.cast
  {α : Sort u} {V : α → Sort v} {n m : α} {a : V n} {b : V m}
  (h : SEq a b) :
  cast (congrArg V h.left) a = b :=
  match h with
  | ⟨Eq.refl _, h⟩ => h.eq
