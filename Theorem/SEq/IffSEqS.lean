module
public import Notation.Logic.SEq
public import Theorem.SEq.SEq


@[expose] public section

public theorem SEq.comm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m} :
  a ≃ b ↔ b ≃ a :=
  Iff.intro SEq.symm SEq.symm
