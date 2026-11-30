import Lemma.Vector.GetRepeat.eq.Get_Mod
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.GetRepeat_AddMul.eq.Get.of.Eq_AddMul)
- [fin](?lemma=Vector.GetRepeat_AddMul.eq.Get.of.Eq_AddMul)
-/
@[path, fin]
private lemma main
  {i : Fin m}
  {j : Fin n}
-- given
  (h_t : t = i * n + j)
  (v : List.Vector α n) :
-- imply
  (v.repeat m)[t]'(by convert AddMul.lt.Mul i j) = v[j] := by
-- proof
  simp [GetElem.getElem]
  simp [GetRepeat.eq.Get_Mod.fin]
  simp [h_t]
  simp [Nat.mod_eq_of_lt j.isLt]

/-- The function view of `GetRepeat_AddMul.eq.Get.of.Eq_AddMul`: the entry of the repeated
function at `t` is the entry of `v` at `j`. -/
@[path, Fun]
private lemma Fun
  {i : Fin m}
  {j : Fin n}
-- given
  (h_t : t = i * n + j)
  (v : Fin n → α) :
-- imply
  v.repeat m ⟨t, by convert AddMul.lt.Mul i j⟩ = v[j] := by
-- proof
  subst h_t
  unfold Function.repeat Function.flatten Function.replicate
  apply congrArg v
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]


-- created on 2025-09-24
-- updated on 2026-11-30
