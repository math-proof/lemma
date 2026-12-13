import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.Mul
import Lemma.Vector.EqMul0_0
import Instance.Data.Tensor.Tensor
open Vector Tensor


/--
attribute generated:
- [path](?lemma=Tensor.EqMul0_0)
- [subst 0](?lemma=Tensor.EqMul0_0.of.Eq_0)
-/
@[path, subst 0]
private lemma main
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (a : α) :
-- imply
  (0 : Tensor α s) * a = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData]
  rw [EqData0'0]
  apply EqMul0_0

@[path, subst 0]
private lemma ndarray
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (a : α) :
-- imply
  (0 : NDArray α s) * a = 0 := by
-- proof
  apply ndarray_data_injective
  funext i
  exact zero_mul a

@[path]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α []) :
-- imply
  (↑(0 : ℕ) : Tensor α []) * x = 0 := by
-- proof
  erw [Nat.cast_zero, Tensor.Mul]
  apply MulZeroClass.zero_mul

@[path]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α []) :
-- imply
  (↑(0 : ℕ) : NDArray α []) * x = 0 := by
-- proof
  have hcast : (↑(0 : ℕ) : NDArray α []) = 0 := by
    apply ndarray_data_injective
    funext i
    exact Nat.cast_zero
  rw [hcast]
  apply ndarray_data_injective
  funext i
  exact zero_mul (x.data ⟨0, by simp⟩)


-- created on 2025-12-23
-- updated on 2026-12-13
