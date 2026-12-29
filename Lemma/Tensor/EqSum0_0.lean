import Lemma.Bool.EqCast.of.SEq
import Lemma.List.ProdEraseIdx.eq.MulProdS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.EqSum_0
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool List Tensor Vector


@[path]
private lemma main
  [AddZeroClass α]
-- given
  (s : List ℕ)
  (d : ℕ) :
-- imply
  (0 : Tensor α s).sum d = 0 := by
-- proof
  unfold Tensor.sum
  rw [EqData0'0]
  rw [EqSplitAt0_0]
  apply Eq.of.EqDataS
  simp
  rw [EqData0'0]
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    rw [@Vector.EqGet0_0.fin]
    let ⟨q, r, h_qr⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_t
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    simp
    rw [@Vector.EqGet0_0.fin]
    rw [EqSplitAt0_0]
    rw [EqSum_0]
    rw [@Vector.EqGet0_0.fin]
  ·
    simp [ProdEraseIdx.eq.MulProdS]

@[path]
private lemma ndarray
  [AddZeroClass α]
-- given
  (s : List ℕ)
  (d : ℕ) :
-- imply
  (0 : NDArray α s).sum d = 0 := by
-- proof
  have hgo : ∀ (k : ℕ) (f : Fin k → α), (∀ i : Fin k, f ⟨i.val, i.isLt⟩ = 0) →
      NDArray.sum.go k f = 0 := by
    intro k
    induction k with
    | zero => intro f hf; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f hf
      rw [NDArray.sum.go.eq_2, hf ⟨0, Nat.zero_lt_succ k⟩,
        ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩),
        _root_.zero_add]
  rw [NDArray.sum.eq_1]
  if h : d < s.length then
    rw [dite_eq_left h]
    apply congrArg NDArray.mk
    funext i
    if hs : (s.drop (d + 1)).prod = 0 then
      rw [dite_eq_left hs]
    else
      rw [dite_eq_right hs]
      apply hgo
      intro a
      rfl
  else
    rw [dite_eq_right h]
    apply congrArg NDArray.mk
    funext i
    exact _root_.add_zero 0


-- created on 2026-07-23
-- updated on 2026-12-13
