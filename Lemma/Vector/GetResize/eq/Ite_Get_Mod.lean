import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetRepeat.eq.Get_Mod
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.GetResize.eq.Ite_Get_Mod)
- [fin](?lemma=Vector.GetResize.eq.Ite_Get_Mod.fin)
-/
@[path, fin]
private lemma main
  [Zero α]
-- given
  (v : List.Vector α m)
  (n : ℕ)
  (i : Fin n) :
-- imply
  (v.resize n)[i] = if h : i < n / m * m then
    v[i % m]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h)))
  else
    0 := by
-- proof
  simp [GetElem.getElem]
  unfold List.Vector.resize
  split_ifs
  <;> rw [GetCast.eq.Get.of.Eq.fin (by simp [EqAddMulDiv])]
  ·
    rw [GetAppend.eq.Get.of.Lt.fin (by grind)]
    rw [GetRepeat.eq.Get_Mod.fin]
  ·
    rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by grind)]
    apply EqGet0_0.fin

@[path, Fun]
private lemma Fun
  [Zero α]
  {n : ℕ}
-- given
  (v : Fin m → α)
  (i : Fin n) :
-- imply
  (v.resize n)[i] = if h : i < n / m * m then
    v[i % m]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h)))
  else
    0 := by
-- proof
  simp [GetElem.getElem]
  unfold Function.resize
  have h_eq : n / m * m + n % m = n := EqAddMulDiv n m
  have h₁ : i.val < n / m * m + n % m := by
    have := i.isLt
    omega
  let j : Fin (n / m * m + n % m) := ⟨i.val, h₁⟩
  have h_j : Fin.cast h_eq.symm i = j := by
    apply Fin.ext
    rfl
  split_ifs with h
  ·
    rw [GetCast.eq.Get.of.Eq.fun.fun h_eq, h_j]
    rw [GetAppend.eq.Get.of.Lt.fun.fun h]
    rw [GetRepeat.eq.Get_Mod.fun]
  ·
    have h₀ : n / m * m ≤ i.val := by omega
    rw [GetCast.eq.Get.of.Eq.fun.fun h_eq, h_j]
    rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fun.fun (i := j) h₀]
    exact EqGet0_0.fun.fun (n := n % m) ⟨i.val - n / m * m, by omega⟩


-- created on 2026-07-13
-- updated on 2026-12-09
