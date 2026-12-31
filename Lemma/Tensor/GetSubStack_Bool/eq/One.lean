import Lemma.Int.Sub0.eq.Neg
import Lemma.Nat.Sub.eq.Zero
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.GetSub.eq.SubGetS
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor Int Nat
set_option maxHeartbeats 500000
attribute [local irreducible] List.prod


@[path]
private lemma main
  [AddGroupWithOne α]
  {n : ℕ}
-- given
  (p : Fin n → Fin n → Bool)
  (i j : Fin n) :
-- imply
  let mask : Tensor α [n, n] := [i < n] [j < n] ((p i j).toNat)
  ((mask - 1).get i).get j = if p i j then
    0
  else -1 := by
-- proof
  intro mask
  subst mask
  rw [GetSub.eq.SubGetS.fin]
  rw [EqGetStack.fin (f := fun k : Fin n => [j < n] ((p k j).toNat : Tensor α [])) (i := i)]
  rw [EqGet1_1.fin (α := α) (s := [n, n]) (i := i)]
  change (([j < n] ((p ⟨i.val, i.isLt⟩ j).toNat : Tensor α []) - (1 : Tensor α [n])).get j =
    if p i j then (0 : Tensor α []) else -1)
  rw [GetSub.eq.SubGetS.fin]
  rw [EqGetStack.fin (f := fun k : Fin n => ((p ⟨i.val, i.isLt⟩ k).toNat : Tensor α [])) (i := j)]
  rw [EqGet1_1.fin (α := α) (s := [n]) (i := j)]
  split_ifs with h
  ·
    simp [h]
    exact Sub.eq.Zero (1 : Tensor α [n].tail)
  ·
    simp [h]
    exact Sub0.eq.Neg (a := (1 : Tensor α [n].tail))

@[path]
private lemma ndarray
  [AddGroupWithOne α]
  {n : ℕ}
-- given
  (p : Fin n → Fin n → Bool)
  (i j : Fin n) :
-- imply
  let mask : NDArray α [n, n] := [i : n] [j : n] ((p i j).toNat)
  ((mask - 1).get i).get j = if p i j then
    0
  else -1 := by
-- proof
  intro mask
  subst mask
  change (((([i : n] [j : n] ((p i j).toNat) : NDArray α [n, n]) - (1 : NDArray α [n, n])).get i).get j =
    if p i j then (0 : NDArray α []) else -1)
  have hsub (s : List ℕ) (A B : NDArray α s) : (A - B).data = fun k => A.data k - B.data k := rfl
  have hone : (1 : NDArray α [n, n]).data = fun _ => (1 : α) := rfl
  have hone0 : (1 : NDArray α []).data = fun _ => (1 : α) := rfl
  have hcast (m : ℕ) : ((m : ℕ) : NDArray α []).data = fun _ => (m : α) := rfl
  have hnne : n ≠ 0 := by
    intro hn
    subst n
    exact i.elim0
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hnne) i.val j.val,
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  split_ifs with h
  ·
    apply congrArg NDArray.mk
    funext k
    have hk : k = ⟨0, by simp [List.tail_cons]⟩ := by
      apply Fin.ext
      exact Nat.lt_one_iff.mp (by simpa [List.tail_cons] using k.isLt)
    subst k
    simp [hsub, NDArray.get, NDArray.toVector, NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Fin.divNat, Fin.modNat, List.tail_cons, List.prod_cons,
      List.prod_nil, hdiv, Nat.mod_eq_of_lt j.isLt, hone, hcast, h]
  ·
    apply congrArg NDArray.mk
    funext k
    have hk : k = ⟨0, by simp [List.tail_cons]⟩ := by
      apply Fin.ext
      exact Nat.lt_one_iff.mp (by simpa [List.tail_cons] using k.isLt)
    subst k
    simp [hsub, NDArray.get, NDArray.toVector, NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Fin.divNat, Fin.modNat, List.tail_cons, List.prod_cons,
      List.prod_nil, hdiv, Nat.mod_eq_of_lt j.isLt, hone, hone0, hcast, h]


-- created on 2025-12-23
-- updated on 2026-12-31
