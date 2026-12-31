import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander


@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (n : ℕ) :
-- imply
  ([i < n] f i).data.length = n * s.prod := by
-- proof
  simp

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (n : ℕ) :
-- imply
  ([i : n] f i).data.length = n * s.prod := by
-- proof
  have hprod : (n :: s).prod = n * s.prod := by
    simp [List.prod_cons]
  rw [Function.length]
  rw [hprod]

@[path]
private lemma fin
  {n : ℕ}
-- given
  (f : Fin n → Tensor α s):
-- imply
  ([i < n] f[i]).data.length = n * s.prod := by
-- proof
  simp

@[path]
private lemma ndarray_fin
  {n : ℕ}
-- given
  (f : Fin n → NDArray α s) :
-- imply
  ([i : n] f[i]).data.length = n * s.prod := by
-- proof
  have hprod : (n :: s).prod = n * s.prod := by
    simp [List.prod_cons]
  rw [Function.length]
  rw [hprod]


-- created on 2025-05-23
-- updated on 2026-12-09
