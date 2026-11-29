import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.EqProd_0.is.In0)
- [comm](?lemma=List.EqProd_0.is.In0)
- [mp](?lemma=List.EqProd_0.is.In0)
- [mpr](?lemma=List.EqProd_0.is.In0)
- [mp.mt](?lemma=List.EqProd_0.is.In0)
- [mpr.mt](?lemma=List.EqProd_0.is.In0)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [MonoidWithZero M]
  [Nontrivial M]
  [NoZeroDivisors M]
-- given
  (l : List M) :
-- imply
  l.prod = 0 ↔ 0 ∈ l :=
-- proof
  List.prod_eq_zero_iff


-- created on 2025-08-02
