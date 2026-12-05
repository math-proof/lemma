import Lemma.Vector.TakeReplicate.eq.Replicate
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (0 : List.Vector α n).take d = 0 := by
-- proof
  repeat rw [Zero.eq.Replicate]
  rw [TakeReplicate.eq.Replicate]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  Function.take d (0 : Fin n → α) = 0 := by
-- proof
  funext i
  simp [Function.take, List.Vector.get_eq_get_toList,
    List.Vector.toList_take, List.Vector.toList_ofFn, List.getElem_take]


-- created on 2025-11-30
-- updated on 2026-12-05
