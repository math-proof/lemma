import Theorem.Data.List.Mul.Part4
open Tensor


@[path]
private lemma main
-- given
  (s out : List ℕ)
  (k i : ℕ) :
-- imply
  List.wrapFlat (List.replicate k 1 ++ s) (List.replicate k 1 ++ out) i =
      List.wrapFlat s out i := by
-- proof
  induction k with
  | zero =>
    simp
  | succ k ih =>
    simp [List.replicate_succ, List.wrapFlat, Nat.mod_one, ih]


-- created on 2026-10-07
-- updated on 2026-12-29
