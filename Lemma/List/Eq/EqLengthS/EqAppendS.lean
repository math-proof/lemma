import Lemma.List.Eq.EqAppendS.EqLengthS
open List


@[path]
private lemma drop
  {a b a' b' : List α}
-- given
  (h₁ : a ++ a' = b ++ b')
  (h₀ : a'.length = b'.length) :
-- imply
  a' = b' := by
-- proof
  apply Eq.EqAppendS.EqLengthS.drop _ h₁
  have := congrArg List.length h₁
  simp only [length_append] at this
  omega


@[path]
private lemma main
  {a b a' b' : List α}
-- given
  (h₁ : a ++ a' = b ++ b')
  (h₀ : a'.length = b'.length) :
-- imply
  a = b := by
-- proof
  apply Eq.EqAppendS.EqLengthS _ h₁
  have := congrArg List.length h₁
  simp only [length_append] at this
  omega


-- created on 2026-07-20
-- updated on 2026-12-31
