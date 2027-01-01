import Lemma.Tensor.EqGetStack
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.ListNat.ListNat.ListNat
import Lean
import Instance.Data.Tensor.Tensor
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Def.Tensor.Tensor.Nat
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetEye.eq.Delta)
- [fin](?lemma=Tensor.GetEye.eq.Delta.fin)
-/
@[path, fin]
private lemma main
  [AddMonoidWithOne α] [CharZero α]
-- given
  (i j : Fin n) :
-- imply
  (Tensor.eye (α := α) n)[i, j] = (i = j : Bool).toNat := by
-- proof
  simp [Tensor.eye]
  have hrow := EqGetStack.fin (fun i : Fin n => [j < n] (↑((i = j : Bool).toNat) : Tensor α [])) i
  have hcol := EqGetStack.fin (fun j : Fin n => (↑((i = j : Bool).toNat) : Tensor α [])) j
  simp [GetElem.getElem] at hrow hcol ⊢
  erw [hrow, hcol]
  rfl

@[path]
private lemma ndarray
  [AddMonoidWithOne α] [CharZero α]
-- given
  (i j : Fin n) :
-- imply
  (NDArray.eye (α := α) n)[i, j] = (i = j : Bool).toNat := by
-- proof
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let N := n + 1
    have hprod : [N, N].prod = N * N := by simp [List.prod_cons, List.prod_nil]
    have hklt : i.val * N + j.val < [N, N].prod := by
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      have hi : i.val < N := i.isLt
      have hj : j.val < N := j.isLt
      have hi1 : i.val + 1 ≤ N := by omega
      have hi' := Nat.mul_le_mul_right N hi1
      rw [Nat.succ_mul] at hi'
      omega
    let k : Fin [N, N].prod := ⟨i.val * N + j.val, hklt⟩
    simp only [GetElem.getElem]
    change ((NDArray.eye (α := α) N).get ⟨i.val, _⟩).get ⟨j.val, _⟩ =
      ↑((i = j : Bool).toNat)
    apply ndarray_data_injective
    funext l
    fin_cases l
    simp only [NDArray.get, NDArray.toVector, List.tail_cons, List.prod_cons, List.prod_nil,
      Nat.mul_one, Nat.add_zero]
    change (NDArray.eye (α := α) N).data k = (i = j : Bool).toNat
    simp only [NDArray.eye]
    have hpair : finProdFinEquiv.symm (k.cast hprod) = (i, j) := by
      rw [finProdFinEquiv_symm_apply]
      apply Prod.ext
      ·
        apply Fin.ext
        change k.val / N = i.val
        simp only [k]
        rw [Nat.mul_comm i.val N, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt,
          Nat.add_zero]
      ·
        apply Fin.ext
        change k.val % N = j.val
        simp only [k]
        rw [Nat.mul_comm i.val N, Nat.mul_add_mod N i.val j.val,
          Nat.mod_eq_of_lt j.isLt]
    rw [hpair]


-- created on 2026-08-23
-- updated on 2026-12-30
