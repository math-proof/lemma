import Lemma.Tensor.Tensordot.as.Matmul.of.GeLengthS
import Lemma.Tensor.SEqReshapeS.of.Eq.Eq.Dvd
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Tensordot.as.Matmul)
- [cast](?lemma=Tensor.Tensordot.eq.Cast_Matmul)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α [n, k]) :
-- imply
  (X.tensordot Y : Tensor α (List.broadcast_shape s [] ++ [m, k])) ≃ X.matmul (Y.reshape (s ++ [n, k]) (by simp)) (by grind) := by
-- proof
  have := Tensordot.as.Matmul.of.GeLengthS (by simp) X Y (s' := [])
  apply this.trans
  apply SEqMatmulS.of.SEq.SEq
  ·
    exact SEq.rfl X
  ·
    apply SEqReshapeS.of.Eq.Eq.Dvd (h_s := by simp) (h := rfl)

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α [n, k]) :
-- imply
  (X.tensordot Y : NDArray α (List.broadcast_shape s [] ++ [m, k])) ≃ X.matmul (Y.reshape (s ++ [n, k]) (by simp)) (by grind) := by
-- proof
  have := Tensordot.as.Matmul.of.GeLengthS.ndarray (by simp) X Y (s' := [])
  apply this.trans
  apply SEqMatmulS.of.SEq.SEq.ndarray
  ·
    exact SEq.rfl X
  ·
    apply SEqReshapeS.of.Eq.Eq.Dvd.ndarray (h_s := by simp) (h := rfl)


-- created on 2026-01-12
-- updated on 2026-12-21
