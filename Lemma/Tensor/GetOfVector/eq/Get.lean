import Instance.Data.Tensor.Tensor
import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.EqUnflattenFlatten
open Vector Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.GetOfVector.eq.Get)
- [fin](?lemma=Tensor.GetOfVector.eq.Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (v : List.Vector (Tensor α s) n)
  (i : Fin n) :
-- imply
  (Tensor.OfVector v)[i] = v[i] := by
-- proof
  unfold Tensor.OfVector
  simp [GetElem.getElem]
  simp [Tensor.get]
  simp [GetElem.getElem]
  congr
  unfold Tensor.toVector
  simp
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq (by simp)
  intro i
  simp [GetElem.getElem]
  erw [GetMap.eq.UFnGet.fin]
  apply Eq.of.EqDataS
  have hi := i.isLt
  have hi : i < n := by
    simp_all
  have h := GetSplitAt_1.eq.GetUnflatten.of.Lt.fin hi (List.Vector.map data v).flatten
  simp at h
  erw [h]
  erw [EqUnflattenFlatten]
  dsimp [Tensor.data]
  apply GetMap.eq.UFnGet.fin

@[path]
private lemma ndarray
-- given
  (v : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  (NDArray.OfVector v)[i] = v[i] := by
-- proof
  simp only [List.tail_cons]
  apply congrArg NDArray.mk
  funext j
  unfold NDArray.OfVector
  have hp : 0 < s.prod := by
    have := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    exact this
  have hj : j.val < s.prod := j.isLt
  have hdiv : (i.val * s.prod + j.val) / s.prod = i.val := by
    rw [Nat.mul_comm i.val s.prod, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i.val * s.prod + j.val) % s.prod = j.val := by
    rw [Nat.mul_comm i.val s.prod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [Function.flatten, Function.map, finProdFinEquiv, Fin.divNat, Fin.modNat, hdiv, hmod]
  rfl


-- created on 2025-10-07
-- updated on 2026-12-28
