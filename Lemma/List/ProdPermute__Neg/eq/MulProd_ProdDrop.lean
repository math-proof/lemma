module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.Permute__Neg.eq.Append_AppendRotateDropTake
public import Lemma.Nat.EqMin.of.Lt
public import Theorem.Nat.LtAdd.of.Lt_Sub
public import Theorem.List.ProdAppend.eq.MulProdS
public import Lemma.Nat.MinAddS.eq.AddMin
public import Lemma.Nat.Val.lt.Sub_1.of.Val.ne.Sub_1
public import Lemma.Bool.UFn.of.Eq
public import Theorem.List.AppendAppend.eq.Append_Append
open List Bool Nat Int
public section


@[path]
private lemma main
  [Monoid α]
  {s : List α}
-- given
  (i : Fin s.length)
  (d : ℕ) :
-- imply
  (s.permute i (-d : ℤ)).prod = ((s.take (i + 1)).take ((s.take (i + 1)).length - (d + 1)) ++ ((s.take (i + 1)).drop ((s.take (i + 1)).length - (d + 1))).rotate ((d + 1) ⊓ (s.take (i + 1)).length - 1)).prod * (s.drop (i + 1)).prod := by
-- proof
  rw [Permute__Neg.eq.Append_AppendRotateDropTake]
  simp_all
  repeat rw [MulProdS.eq.ProdAppend]
  apply UFn.of.Eq _ List.prod
  rw [Append_Append.eq.AppendAppend]


-- created on 2025-07-14
-- updated on 2026-11-29
