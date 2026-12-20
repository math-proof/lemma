import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.PermuteTail.as.Rotate.of.LeLength
open Bool Tensor Nat


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : Tensor α s) :
-- imply
  have h : s.rotate (s.length - 1) = s.take (s.length - n) ++ (s.drop (s.length - n)).rotate (n ⊓ s.length - 1) := by
    simp [Sub.eq.Zero.of.Le h]
    grind
  X.permuteTail n = cast (congrArg (Tensor α) h) (X.rotate (s.length - 1)) := by
-- proof
  apply Eq_Cast.of.SEq
  apply PermuteTail.as.Rotate.of.LeLength h

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : NDArray α s) :
-- imply
  have h : s.rotate (s.length - 1) = s.take (s.length - n) ++ (s.drop (s.length - n)).rotate (n ⊓ s.length - 1) := by
    simp [Sub.eq.Zero.of.Le h]
    grind
  X.permuteTail n = cast (congrArg (NDArray α) h) (X.rotate (s.length - 1)) := by
-- proof
  apply Eq_Cast.of.SEq
  apply PermuteTail.as.Rotate.of.LeLength.ndarray h


-- created on 2025-10-17
-- updated on 2026-12-20
