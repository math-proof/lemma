module
public import Def.Logic.SEq
@[expose] public section


theorem SEq.cast.comm
  {α : Sort u} {V : α → Sort v} {n m : α} {a : V n} {b : V m}
  (h : SEq a b) :
  a = cast (congrArg V h.left.symm) b :=
  match h with
  | ⟨Eq.refl _, h⟩ => h.eq
