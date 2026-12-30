import Lemma.Tensor.EqGetStack
import Def.LinearAlgebra.Matrix.Dense
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


@[path]
private lemma main
-- given
  (f : Fin m → Fin n → Tensor α []) :
-- imply
  ([i < m] [j < n] f i j).toMatrix = f := by
-- proof
  ext i j
  simp only [Tensor.toMatrix]
  have hrow := EqGetStack.fin (fun i : Fin m => [j < n] f i j) i
  have hcol := EqGetStack.fin (fun j : Fin n => f i j) j
  simp [GetElem.getElem] at hrow hcol ⊢
  erw [hrow, hcol]

@[path]
private lemma ndarray
-- given
  (f : Fin m → Fin n → NDArray α []) :
-- imply
  ([i : m] [j : n] f i j).toMatrix = f := by
-- proof
  funext i j
  apply ndarray_data_injective
  funext k
  have hn : n > 0 := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    exact Fin.elim0 j
  have hj : j.val < n := j.isLt
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm i.val n, Nat.add_mul_div_left j.val i.val hn,
      Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.mul_comm i.val n, Nat.add_mul_mod_self_left j.val n i.val,
      Nat.mod_eq_of_lt hj]
  simp only [NDArray.toMatrix]
  simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
  simp only [List.prod_cons, List.prod_nil, mul_one, Nat.mod_one, Nat.div_one]
  simp only [hdiv, hmod]
  fin_cases k
  congr 2


-- created on 2019-10-16
-- updated on 2026-12-28
