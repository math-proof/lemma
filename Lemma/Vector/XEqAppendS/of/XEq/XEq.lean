import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
import Lemma.Vector.XEq.is.All_XEqGetS
open Vector


@[path]
private lemma main
  [XEq α]
  {a a' : List.Vector α n}
  {b b' : List.Vector α m}
-- given
  (ha : a ≈ a')
  (hb : b ≈ b') :
-- imply
  a ++ b ≈ a' ++ b' := by
-- proof
  apply XEq.of.All_XEqGetS
  intro i
  if hi : (i : ℕ) < n then
    erw [GetAppend.eq.Get.of.Lt hi]
    erw [GetAppend.eq.Get.of.Lt (a := a') hi]
    exact (All_XEqGetS.of.XEq ha) ⟨i, hi⟩
  else
    have hge : (i : ℕ) ≥ n := Nat.le_of_not_gt hi
    have hlt : (i : ℕ) < n + m := i.isLt
    erw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge hge hlt]
    erw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge (a := a') hge hlt]
    exact (All_XEqGetS.of.XEq hb) ⟨(i : ℕ) - n, by grind⟩

@[path]
private lemma Fun
  [XEq α]
  {a a' : Fin n → α}
  {b b' : Fin m → α}
-- given
  (ha : a ≈ a')
  (hb : b ≈ b') :
-- imply
  a ++ b ≈ a' ++ b' := by
-- proof
  intro i
  if hi : (i : ℕ) < n then
    let j : Fin n := ⟨i, hi⟩
    have hi_eq : i = j.castAdd m := Fin.ext rfl
    rw [hi_eq]
    change Fin.append a b (j.castAdd m) ≈ Fin.append a' b' (j.castAdd m)
    rw [j.append_left a b, j.append_left a' b']
    exact @All_XEqGetS.of.XEq.fun α n _ a a'
      ha j
  else
    have hge : (i : ℕ) ≥ n := Nat.le_of_not_gt hi
    let j : Fin m := ⟨(i : ℕ) - n, by grind⟩
    have hi_eq : i = j.natAdd n := by
      apply Fin.ext
      simp [j, Nat.add_sub_cancel' hge]
    rw [hi_eq]
    change Fin.append a b (j.natAdd n) ≈ Fin.append a' b' (j.natAdd n)
    rw [j.append_right a b, j.append_right a' b']
    exact @All_XEqGetS.of.XEq.fun α m _ b b'
      hb j


-- created on 2026-08-19
-- updated on 2026-12-07
