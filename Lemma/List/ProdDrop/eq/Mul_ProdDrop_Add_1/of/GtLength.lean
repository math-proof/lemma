module
public import Lemma.List.Drop.eq.Cons_Drop_Add_1.of.GtLength
public import Lemma.List.ProdCons.eq.Mul_Prod
open List


/--
attribute generated:
- [path](?lemma=List.ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength)
- [comm](?lemma=List.Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength)
-/
@[path, comm]
private lemma main
  [Mul α] [One α]
  {s : List α}
  {i : ℕ}
-- given
  (h : s.length > i) :
-- imply
  (s.drop i).prod = s[i] * (s.drop (i + 1)).prod := by
-- proof
  rw [Drop.eq.Cons_Drop_Add_1.of.GtLength h]
  rw [ProdCons.eq.Mul_Prod]


-- created on 2025-06-08
-- updated on 2026-12-07
