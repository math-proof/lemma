import Lemma.Tensor.MeanDiv.eq.DivMean
import Lemma.Tensor.Sum.eq.Zero
import Lemma.Tensor.Div.eq.DivDivS.of.Ne_0
import Lemma.Nat.Div.eq.HDiv
import Instance.Coe.Tensor.Tensor
import Instance.Data.Nat.Nat
open Tensor Vector Bool Nat
set_option maxHeartbeats 250000


/--
[Token-Level Policy Gradient Loss](https://arxiv.org/pdf/2503.14476#page=6)

notation is slightly different from pytorch:

X.sum = X.sum (-1)

X.mean = X.mean (-1)
-/
@[path]
private lemma main
  [Semifield float]
  [CharZero float]
-- given
  (loss : Tensor float [batch_size, seq_length])
  (mask : Tensor Bool [batch_size, seq_length]) :
-- imply
  let mask : Tensor float [batch_size, seq_length] := mask
  let mask.sum : Tensor float [batch_size] := mask.sum
  let loss.sum : Tensor float [batch_size] := loss.sum
  let mask.sum.mean : Tensor float [] := mask.sum.mean
  loss.sum.sum / mask.sum.sum = (loss.sum / mask.sum.mean).mean := by
-- proof
  intro mask mask.sum loss.sum mask.sum.mean
  rw [MeanDiv.eq.DivMean]
  simp [mask.sum.mean]
  simp [Tensor.mean]
  if hb : batch_size = 0 then
    subst hb
    rw [Sum.eq.Zero (X := loss.sum)]
    rw [Sum.eq.Zero (X := mask.sum)]
    repeat erw [EqDiv0_0.scalar]
  else
    erw [Div.eq.DivDivS.of.Ne_0 (A := ↑batch_size)]
    .
      simp [HDiv.hDiv]
      apply Eq.of.EqDataS
      ext i
      simp [Div.eq.HDiv]
      erw [DataDiv.eq.DivDataS]
      erw [GetDiv.eq.DivGetS.fin]
      fin_cases i
      simp [GetElem.getElem]
    .
      have := Ne.of.NotEq hb
      simp_all

@[path]
private lemma ndarray
  [Semifield float]
  [CharZero float]
-- given
  (loss : NDArray float [batch_size, seq_length])
  (mask : NDArray Bool [batch_size, seq_length]) :
-- imply
  let mask : NDArray float [batch_size, seq_length] := mask
  let mask.sum : NDArray float [batch_size] := mask.sum
  let loss.sum : NDArray float [batch_size] := loss.sum
  let mask.sum.mean : NDArray float [] := mask.sum.mean
  loss.sum.sum / mask.sum.sum = (loss.sum / mask.sum.mean).mean := by
-- proof
  intro mask mask.sum loss.sum mask.sum.mean
  rw [MeanDiv.eq.DivMean.ndarray]
  simp [mask.sum.mean]
  simp [NDArray.mean]
  if hb : batch_size = 0 then
    subst hb
    rw [Sum.eq.Zero.ndarray (X := loss.sum)]
    rw [Sum.eq.Zero.ndarray (X := mask.sum)]
    repeat erw [EqDiv0_0.ndarray_scalar]
  else
    erw [Div.eq.DivDivS.of.Ne_0.ndarray (A := ↑batch_size)]
    .
      simp [HDiv.hDiv]
      apply congrArg NDArray.mk
      funext i
      simp [Div.eq.HDiv]
      fin_cases i
      simp
    .
      have := Ne.of.NotEq hb
      simp_all


-- created on 2025-08-29
-- updated on 2026-12-28
