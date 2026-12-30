import Lemma.Tensor.GetUnflattenDataStack.eq.Data
import Lemma.Bool.SEq.is.Eq
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor Vector List Bool


@[path]
private lemma fin
-- given
  (f : Fin n → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f[i]).data.array_slice (i * s.prod) s.prod ≃ f[i].data := by
-- proof
  have := ArraySlice.as.GetUnflatten ([i < n] f[i]).data i
  simp at this
  apply this.trans
  apply SEq.of.Eq
  apply GetUnflattenDataStack.eq.Data.fin

@[path]
private lemma ndarray_fin
-- given
  (f : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  Function.SEq (Function.array_slice ([i : n] f[i]).data (i * s.prod) s.prod)
    f[i].data := by
-- proof
  have hmin : s.prod ⊓ ((n :: s).prod - i * s.prod) = s.prod := by
    simp only [List.prod_cons]
    exact Nat.EqMin_SubMulS s.prod i
  refine ⟨hmin, ?_⟩
  have hcast {p q : ℕ} (h : p = q) (g : Fin p → α) (j : Fin q) :
    cast (congrArg (fun k => Fin k → α) h) g j = g (Fin.cast h.symm j) := by
    subst q
    rfl
  have heq : (cast (congrArg (fun k => Fin k → α) hmin)
      (Function.array_slice ([i : n] f[i]).data (i * s.prod) s.prod)) = f[i].data := by
    funext j
    rw [hcast hmin]
    simp only [Function.array_slice, Fin.val_cast]
    simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, List.prod_cons]
    have hp : 0 < s.prod := by
      have := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      exact this
    have hj : j.val < s.prod := j.isLt
    have hdiv : (i.val * s.prod + j.val) / s.prod = i.val := by
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i.val * s.prod + j.val) % s.prod = j.val := by
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [hdiv, hmod]
  exact heq ▸ (cast_heq _ _).symm

@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f i).data.array_slice (i * s.prod) s.prod ≃ (f i).data :=
-- proof
  fin (fun k : Fin n => f k) i

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (i : Fin n) :
-- imply
  Function.SEq (Function.array_slice ([i : n] f i).data (i * s.prod) s.prod)
    (f i).data :=
-- proof
  ndarray_fin (fun k : Fin n => f k) i


-- created on 2025-05-23
-- updated on 2026-12-28
