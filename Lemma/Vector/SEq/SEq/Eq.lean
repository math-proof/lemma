import Notation.Logic.SEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma mpr
  {V : α → Sort v}
  {f f' : ι → β}
  {p : β → V n}
  {g : ι → V m}
-- given
  (h₀ : f i = f' i)
  (h₁ : p (f' i) ≃ g i) :
-- imply
  p (f i) ≃ g i := by
-- proof
  simp [SEq] at *
  simp_all [h₀, h₁]

@[path]
private lemma main
  {V : α → Sort v}
  {f f' : ι → β}
  {p : β → V n}
  {g : ι → V m}
-- given
  (h₀ : f i = f' i)
  (h₁ : p (f i) ≃ g i) :
-- imply
  p (f' i) ≃ g i := by
-- proof
  simp [SEq] at *
  simp_all [h₀, h₁]


-- created on 2025-05-23
-- updated on 2026-12-15
