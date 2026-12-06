import Lemma.Vector.EqGet0_0
import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n m : ℕ) :
-- imply
  (0 : List.Vector α n) ++ (0 : List.Vector α m) = (0 : List.Vector α (n + m)) := by
-- proof
  ext i
  if h_i : n > i then
    rw [GetAppend.eq.Get.of.Lt.fin h_i]
    simp [EqGet0_0.fin]
  else
    rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by grind) (by grind)]
    simp [EqGet0_0.fin]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n m : ℕ) :
-- imply
  (0 : Fin n → α) ++ (0 : Fin m → α) = (0 : Fin (n + m) → α) := by
-- proof
  funext i
  change Fin.append (0 : Fin n → α) (0 : Fin m → α) i = 0
  if h_i : i.val < n then
    let j : Fin n := ⟨i.val, h_i⟩
    have h_eq : i = j.castAdd m := Fin.ext rfl
    rw [h_eq, Fin.append_left]
    rfl
  else
    have h_ge : n ≤ i.val := by omega
    let j : Fin m := ⟨i.val - n, by omega⟩
    have h_eq : i = j.natAdd n := by
      apply Fin.ext
      simp [j, Nat.add_sub_cancel' h_ge]
    rw [h_eq, Fin.append_right]
    rfl


-- created on 2026-07-12
-- updated on 2026-12-06
