module
public import Theorem.SEq.NotSEq.NotSEq
@[expose] public section


theorem SEq.trans
  (h₀ : SEq a b)
  (h₁ : SEq b c) :
  SEq a c :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩
