module
public import Theorem.SEq.SEq
@[expose] public section


theorem SEq.trans
  (h₀ : SEq a b)
  (h₁ : SEq b c) :
  SEq a c :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩


theorem Not.SEq.symm
  {α : Sort u} {Vector : α → Sort v} {n m : α} {a : Vector n} {b : Vector m}
  (h : ¬SEq a b) :
  ¬SEq b a :=
  fun h' => h h'.symm
