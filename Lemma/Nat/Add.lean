module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Add)
- [comm](?lemma=Nat.Add.comm)
-/
@[path, comm]
private lemma main
  [AddCommMagma α]
-- given
  (a b : α) :
-- imply
  a + b = b + a :=
-- proof
  add_comm a b


-- created on 2024-07-01
-- updated on 2026-12-10
