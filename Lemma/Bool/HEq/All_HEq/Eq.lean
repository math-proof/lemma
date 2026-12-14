module
public import Lemma.Bool.EqCast.of.HEq
public import Lemma.Bool.HEq.All_Eq_CastSymm.Eq.Eq
open Bool Nat


@[path]
private lemma main
  {f : α → β}
  {g : α' → β'}
-- given
  (h₀ : β = β')
  (h₁ : ∀ a : α, (f a) ≍ (g (cast h a))) :
-- imply
  f ≍ g := by
-- proof
  apply HEq.All_Eq_CastSymm.Eq.Eq
  ·
    intro a
    apply Eq_Cast.of.HEq
    specialize h₁ a
    assumption
  ·
    exact h₀


-- created on 2025-07-16
-- updated on 2026-12-14
