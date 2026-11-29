import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Le.of.EqAdd.Ge_0)
- [comm 2](?lemma=Int.Le.of.EqAdd.Ge_0)
-/
@[path, comm 2]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {a b c : α}
-- given
  (h₀ : a ≥ 0)
  (h₁ : c = a + b) :
-- imply
  c ≥ b := by
-- proof
  grind


-- created on 2025-03-20
-- updated on 2026-10-26
