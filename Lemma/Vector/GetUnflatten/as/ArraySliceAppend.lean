import Lemma.Bool.SEq.is.Eq
import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Vector.Unflatten.eq.AppendUnflattenS.of.SEq_Append
import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Bool.SEqCast.of.Eq
import Lemma.Vector.GetUnflatten.as.ArraySlice.of.Lt
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Bool Nat


@[path]
private lemma main
-- given
  (a : List.Vector α (m * k))
  (b : List.Vector α (n * k))
  (i : Fin m) :
-- imply
  a.unflatten[i] ≃ (a ++ b).array_slice (i * k) k := by
-- proof
  have h_prod := (Nat.add_mul m n k).symm
  let ab : List.Vector α ((m + n) * k) := cast (by simp_all) (a ++ b)
  have h_ab : ab ≃ a ++ b := by
    simp [ab]
    apply SEqCast.of.Eq h_prod
  apply SEq.of.SEq.SEq (c := ab.unflatten[i])
  ·
    rw [Unflatten.eq.AppendUnflattenS.of.SEq_Append h_ab]
    rw [GetAppend.eq.Get]
  ·
    apply SEq.of.SEq.SEq (c := ab.array_slice (i * k) k)
    ·
      apply SEqArraySliceS.of.SEq.Eq.Eq rfl rfl ∘ SEq_Cast.of.SEq.Eq (by assumption) ∘ SEq.of.Eq
      rfl
    ·
      apply GetUnflatten.as.ArraySlice.of.Lt

@[path]
private lemma Fun
-- given
  (a : Fin (m * k) → α)
  (b : Fin (n * k) → α)
  (i : Fin m) :
-- imply
  a.unflatten[i] ＝ (Function.array_slice (a ++ b) (i * k) k) := by
-- proof
  unfold HEqual.hEqual instHEqualFinFun
  have h_im : i.val + 1 ≤ m := i.isLt
  have h_ik : i.val * k + k ≤ m * k := by
    have h_mul : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k h_im
    nlinarith
  have hmin : min k (m * k + n * k - i.val * k) = k := Nat.min_eq_left (by omega)
  constructor
  · exact hmin.symm
  ·
    apply HEq.of.Val.fun
    rw [List.ofFn_congr hmin, List.ofFn_inj]
    funext j
    have h_lt : i.val * k + j.val < m * k := by
      have := j.isLt
      omega
    change a[finProdFinEquiv (i, j)] = (a ++ b) ⟨i.val * k + j.val, by omega⟩
    rw [GetAppend.eq.Get.of.Lt.fun.fun h_lt]
    apply congrArg a
    apply Fin.ext
    simp [finProdFinEquiv]
    ring


-- created on 2025-07-15
-- updated on 2026-12-09
