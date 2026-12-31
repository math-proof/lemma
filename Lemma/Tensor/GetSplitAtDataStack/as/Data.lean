import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten
import Lemma.Vector.EqUnflattenFlatten
import Lemma.Vector.EqGetRange
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor Vector


@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (i : Fin n) :
-- imply
  (([i < n] f i).data.splitAt 1)[i] ≃ (f i).data := by
-- proof
  simp [SEq]
  unfold Stack Tensor.OfVector
  simp only [GetElem.getElem]
  have h_i := i.isLt
  have := GetSplitAt_1.eq.GetUnflatten.fin ((List.Vector.map Tensor.data ((List.Vector.range n).map (fun i : Fin n ↦ f i))).flatten) i
  erw [this]
  erw [EqUnflattenFlatten]
  erw [GetMap.eq.UFnGet.fin]
  congr
  erw [GetMap.eq.UFnGet.fin]
  congr
  apply EqGetRange i

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (i : Fin n) :
-- imply
  Function.SEq (Function.splitAt (s := n :: s)
    ((NDArray.Stack n (fun k : Fin n => f k)).data) 1 ⟨i, by simp⟩) (f i).data := by
-- proof
  have h := Vector.GetSplitAt_1.eq.GetUnflatten.fun
    (n := n) (s := s) (v := (NDArray.Stack n (fun k : Fin n => f k)).data) i
  refine ⟨by simp, ?_⟩
  apply heq_of_eq
  rw [h]
  funext j
  if hp : s.prod = 0 then
    exact Fin.elim0 (hp ▸ j)
  else
    have hp0 : 0 < s.prod := Nat.pos_of_ne_zero hp
    have hj : j.val < s.prod := j.isLt
    have hdiv : (j.val + s.prod * i.val) / s.prod = i.val := by
      rw [Nat.add_mul_div_left j.val i.val hp0, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (j.val + s.prod * i.val) % s.prod = j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    unfold Function.unflatten
    simp only [finProdFinEquiv, NDArray.Stack]
    change (f ((j.val + s.prod * i.val) / s.prod)).data
      ⟨(j.val + s.prod * i.val) % s.prod, _⟩ = (f i.val).data j
    rw [hdiv]
    congr 1
    apply Fin.ext
    exact hmod


-- created on 2025-07-16
-- updated on 2026-12-13
