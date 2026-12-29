import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Vector.EqDiv0_0
import Instance.Div.Tensor
import Instance.HDiv.Tensor.Type.Tensor
open Tensor Vector Rat


@[path]
private lemma main
  [GroupWithZero α]
-- given
  (X : Tensor α s) :
-- imply
  0 / X = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [EqData0'0]
  simp [HDiv.hDiv]
  simp [Div.div]
  rw [EqData0'0]
  apply EqDiv0_0 X.data

@[path]
private lemma ndarray
  [GroupWithZero α]
-- given
  (X : NDArray α s) :
-- imply
  0 / X = 0 := by
-- proof
  change (⟨0 / X.data⟩ : NDArray α s) = 0
  congr 1
  funext i
  exact zero_div (X.data i)

@[path]
private lemma scalar
  [GroupWithZero α]
-- given
  (x : α)
  (s : List ℕ) :
-- imply
  (0 : Tensor α s) / x = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [EqData0'0]
  simp [HDiv.hDiv]
  rw [EqData0'0]
  ext i
  simp
  rw [EqGet0_0.fin]
  apply EqDiv0_0 (a := x)

@[path]
private lemma ndarray_scalar
  [GroupWithZero α]
-- given
  (x : α)
  (s : List ℕ) :
-- imply
  (0 : NDArray α s) / x = 0 := by
-- proof
  change (⟨fun _ : Fin s.prod => (0 : α) / x⟩ : NDArray α s) = 0
  congr 1
  funext i
  exact zero_div x


-- created on 2025-09-04
-- updated on 2026-12-29
