module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.ProdAppend.eq.MulProdS)
- [comm](?lemma=List.MulProdS.eq.ProdAppend)
-/
@[path, comm]
private lemma main
  [Monoid α]
-- given
  (a b : List α) :
-- imply
  (a ++ b).prod = a.prod * b.prod :=
-- proof
  List.prod_append


-- created on 2025-06-14
-- updated on 2026-12-05
