import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Real.PowMul.eq.MulPowS)
- [comm](?lemma=Real.MulPowS.eq.PowMul)
-/
@[path, comm]
private lemma main
  [CommMonoid α]
  {a b : α}
  {n : ℕ} :
-- imply
  (a * b) ^ n = a ^ n * b ^ n :=
-- proof
  mul_pow a b n


-- created on 2018-08-20
-- updated on 2026-10-26
