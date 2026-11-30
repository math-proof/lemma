import Instance.Data.Fin.Exp
import Instance.Data.Fin.Fun
import Instance.Data.Vector.Functions
import Lemma.Real.GtExp_0
import Lemma.Vector.Sum.eq.Sum_Get
import Lemma.Finset.Lt0Sum.of.All_Gt_0.Ne_Empty
open Exp Vector Finset Real


@[path]
private lemma main
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : List.Vector α n) :
-- imply
  (exp x).sum > 0 := by
-- proof
  rw [Sum.eq.Sum_Get]
  apply Lt0Sum.of.All_Gt_0.Ne_Empty
  .
    apply Ne_Empty.of.Any_In
    aesop
  .
    simp [Exp.exp]
    intro i
    apply ExpPos.exp_pos

@[path, Fun]
private lemma Fun
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : Fin n → α) :
-- imply
  Function.sumFin (exp x) > 0 := by
-- proof
  rw [Function.sumFin, List.sum_ofFn]
  apply Lt0Sum.of.All_Gt_0.Ne_Empty (s := Finset.univ)
  .
    apply Finset.univ_nonempty.ne_empty
  .
    intro i _
    exact Real.GtExp_0 x[i]


-- created on 2025-10-07
-- updated on 2026-11-29
