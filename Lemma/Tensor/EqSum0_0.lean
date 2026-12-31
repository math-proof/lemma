import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Bool.EqCast.of.SEq
import Lemma.List.ProdEraseIdx.eq.MulProdS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.EqSum_0
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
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
  apply congrArg NDArray.mk
  funext j
  have zero_rows {m n : ℕ} : (List.ofFn (fun _ : Fin m => (0 : Fin n → α))).sum = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.ofFn_succ, List.sum_cons, ih, _root_.zero_add]
  have size (t : List ℕ) (a : ℕ) :
    (t.take a).prod * ((t.drop a).drop 1).prod = (t.eraseIdx a).prod := by simp; grind
  change ((0 : NDArray α s).sum d).data j = 0
  unfold NDArray.sum Function.sumAxis
  dsimp only
  rw [GetCast.eq.Get.of.Eq.fun (size s d)]
  exact congrFun (zero_rows (m := ((s.drop d).take 1).prod)
    (n := ((s.drop d).drop 1).prod)) _


-- created on 2026-07-23
-- updated on 2026-12-29
