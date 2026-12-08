import Syntax.Data.Tensor.Stack
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.EqUnflattenFlatten
open Vector


@[path]
private lemma fin
-- given
  (f : Fin n → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f i).data.unflatten[i] = (f i).data := by
-- proof
  unfold Stack Tensor.OfVector
  erw [← Eq_UnflattenFlatten]
  simp [GetElem.getElem]
  erw [GetMap.eq.UFnGet.fin]
  congr
  simp [List.Vector.get]
  simp [List.Vector.range]

@[path]
private lemma ndarray_fin
-- given
  (f : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f[i]).data.unflatten[i] = f[i].data := by
-- proof
  funext j
  change Function.unflatten ([i : n] f[i]).data i j = f[i].data j
  have h := Vector.GetUnflatten.eq.Get_AddMul.fun
    (v := ([i : n] f[i]).data) (m := n) (n := s.prod) i j
  have hidx : i.val * s.prod + j.val < (n :: s).prod := by
    rw [List.prod_cons]
    calc
      _ < i.val * s.prod + s.prod := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * s.prod := (Nat.succ_mul _ _).symm
      _ ≤ n * s.prod := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  change Function.unflatten ([i : n] f[i]).data i j = ([i : n] f[i]).data ⟨i.val * s.prod + j.val, hidx⟩ at h
  rw [h]
  unfold NDArray.Stack
  have hp : 0 < s.prod := by
    have := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    exact this
  have hj : j.val < s.prod := j.isLt
  have hdiv : (i.val * s.prod + j.val) / s.prod = i.val := by
    rw [Nat.mul_comm i.val s.prod, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i.val * s.prod + j.val) % s.prod = j.val := by
    rw [Nat.mul_comm i.val s.prod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [hdiv, hmod]
  congr 1

@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f i).data.unflatten[i] = (f i).data := by
-- proof
  apply fin

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f i).data.unflatten[i] = (f i).data := by
-- proof
  exact ndarray_fin (fun k : Fin n => f k) i


-- created on 2025-07-17
-- updated on 2026-12-08
