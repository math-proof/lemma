module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Ite.eq.SubIte)
- [comm](?lemma=Nat.SubIte.eq.Ite)
-/
@[path, comm]
private lemma main
  [Decidable p]
  [Sub α]
  {a b c : α} :
-- imply
  (if p then a - c else b - c) = (if p then a else b) - c := by
-- proof
  split_ifs <;> rfl


-- created on 2018-02-22
-- updated on 2026-12-06
