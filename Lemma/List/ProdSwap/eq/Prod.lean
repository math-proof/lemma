module
public import Lemma.List.Swap.eq.Ite
public import Lemma.Bool.Ne.is.NotEq
public import Lemma.List.ProdAppendAppend_Cons_Slice_Add_1_Cons_Drop.eq.Prod.Lt.GtLength
public import Lemma.Nat.Lt.is.Le.et.Ne
open List Bool Nat


@[path]
private lemma main
  [CommMonoid α]
-- given
  (s : List α)
  (i j : ℕ) :
-- imply
  (s.swap i j).prod = s.prod := by
-- proof
  rw [Swap.eq.Ite]
  split_ifs with h_eq h_lt? h_j h_i
  ·
    rfl
  ·
    apply ProdAppendAppend_Cons_Slice_Add_1_Cons_Drop.eq.Prod.Lt.GtLength h_j h_lt?
  ·
    rfl
  ·
    apply ProdAppendAppend_Cons_Slice_Add_1_Cons_Drop.eq.Prod.Lt.GtLength h_i
    apply Lt.of.Le.et.Ne
    ·
      apply Le.of.NotGt h_lt?
    ·
      symm
      apply Ne.of.NotEq h_eq
  ·
    rfl


-- created on 2025-06-14
-- updated on 2026-12-30
