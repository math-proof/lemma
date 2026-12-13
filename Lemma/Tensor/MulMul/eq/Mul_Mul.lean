import Lemma.Tensor.Mul
import Instance.Data.Tensor.Tensor
open Tensor


@[path]
private lemma main
  [Semigroup α]
-- given
  (X Y Z : Tensor α []) :
-- imply
  X * Y * Z = X * (Y * Z) := by
-- proof
  simp only [Tensor.Mul]
  exact mul_assoc X Y Z

@[path]
private lemma ndarray
  [Semigroup α]
-- given
  (X Y Z : NDArray α []) :
-- imply
  X * Y * Z = X * (Y * Z) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  have hi : i.val < 1 := by
    have := i.isLt
    simpa [List.prod] using this
  have hi0 : i = ⟨0, by simp [List.prod]⟩ :=
    Fin.ext (Nat.lt_one_iff.mp hi)
  rw [hi0]
  exact mul_assoc (X.data ⟨0, by simp [List.prod]⟩)
    (Y.data ⟨0, by simp [List.prod]⟩) (Z.data ⟨0, by simp [List.prod]⟩)


-- created on 2026-09-06
-- updated on 2026-12-13
