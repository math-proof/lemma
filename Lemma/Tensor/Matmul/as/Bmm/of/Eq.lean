import Lemma.Tensor.Matmul.as.Bmm
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Matmul.as.Bmm.of.Eq)
- [cast](?lemma=Tensor.Matmul.eq.Cast_Bmm.of.Eq)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s = s')
  (X : Tensor α (s ++ [m, k]))
  (Y : Tensor α (s' ++ [k, n])) :
-- imply
  X.matmul Y (by grind) ≃ (cast (congrArg (Tensor α) (by grind)) X : Tensor α (s' ++ [m, k])).bmm Y := by
-- proof
  subst h_s
  apply Matmul.as.Bmm

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s = s')
  (X : NDArray α (s ++ [m, k]))
  (Y : NDArray α (s' ++ [k, n])) :
-- imply
  X.matmul Y (by grind) ≃ (cast (congrArg (NDArray α) (by grind)) X : NDArray α (s' ++ [m, k])).bmm Y := by
-- proof
  subst h_s
  apply Matmul.as.Bmm.ndarray


-- created on 2026-07-10
-- updated on 2026-12-25
