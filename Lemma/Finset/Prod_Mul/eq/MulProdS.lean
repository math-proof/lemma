import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Finset.Prod_Mul.eq.MulProdS)
- [comm](?lemma=Finset.MulProdS.eq.Prod_Mul)
-/
@[path, comm]
private lemma main
  [DecidableEq ι]
  [CommMonoid α]
  {s : Finset ι}
  {a b : ι → α} :
-- imply
  ∏ i ∈ s, a i * b i = (∏ i ∈ s, a i) * ∏ i ∈ s, b i := by
-- proof
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert j s hj ih =>
    simp [Finset.prod_insert hj]
    simp_all [mul_assoc, mul_left_comm]


-- created on 2018-04-14
