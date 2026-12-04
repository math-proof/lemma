module
public import Notation.Logic.SEq

@[expose] public section

@[refl]
public theorem SEq.rfl
  {α : Sort u} {V : α → Sort v} {n : α}
  (a : V n) :
  a ≃ a :=
  ⟨by rfl, HEq.rfl⟩
