import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt
import Lemma.Tensor.GetUnflattenDataStack.eq.Data
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.EqGetStack)
- [fin](?lemma=Tensor.EqGetStack.fin)
-/
@[path, fin]
private lemma main
-- given
  (f : Fin n → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f ⟨i.val, i.isLt⟩)[i] = f ⟨i.val, i.isLt⟩ := by
-- proof
  simp [GetElem.getElem]
  simp [Tensor.get]
  simp [GetElem.getElem]
  unfold Tensor.toVector
  simp
  erw [GetCast.eq.Get.of.Eq.fin (by simp_all) ((([i < n] f ⟨i.val, i.isLt⟩).data.splitAt 1).map (fun data ↦ (⟨data⟩ : Tensor α s)))]
  apply Eq.of.EqDataS
  simp
  have := GetUnflattenDataStack.eq.Data.fin (f := f) (i := ⟨i.val, i.isLt⟩)
  simp [GetElem.getElem] at this
  erw [GetMap.eq.UFnGet.fin]
  erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin]
  assumption

@[path]
private lemma ndarray
-- given
  (f : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f[i])[i] = f[i] := by
-- proof
  apply congrArg NDArray.mk
  funext j
  simp only [NDArray.Stack, List.tail_cons]
  if hp : s.prod = 0 then
    exact Fin.elim0 (hp ▸ j)
  else
    have hp0 : 0 < s.prod := Nat.pos_of_ne_zero hp
    congr 1
    ·
      congr 1
      apply Fin.ext
      change (i.val * s.prod + j.val) / s.prod = i.val
      have hj : j.val < s.prod := by simpa using j.isLt
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_div hp0 i.val j.val,
        Nat.div_eq_of_lt hj, Nat.add_zero]
    ·
      apply Fin.ext
      change (i.val * s.prod + j.val) % s.prod = j.val
      have hj : j.val < s.prod := by simpa using j.isLt
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_mod s.prod i.val j.val,
        Nat.mod_eq_of_lt hj]

@[path, fin]
private lemma «fun»
-- given
  (f : ℕ → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f i)[i] = f i :=
-- proof
  main (fun k : Fin n => f k) i

@[path]
private lemma ndarray_fun
-- given
  (f : ℕ → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f i)[i] = f i :=
-- proof
  ndarray (fun k : Fin n => f k) i


-- created on 2025-05-23
-- updated on 2026-12-13
