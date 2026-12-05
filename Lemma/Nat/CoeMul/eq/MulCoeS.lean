module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.CoeMul.eq.MulCoeS)
- [comm](?lemma=Nat.MulCoeS.eq.CoeMul)
-/
@[path, comm]
private lemma main
  [NonAssocSemiring α]
  {a b : ℕ} :
-- imply
  ((a * b : ℕ) : α) = a * b :=
-- proof
  Nat.cast_mul a b


-- created on 2025-03-30
-- updated on 2026-12-05
