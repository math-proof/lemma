import Def.Data.Vector.Basic.Part2
import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Vector.GetFlatten_AddMul.eq.Get
open Vector Nat Fin


/--
attribute generated:
- [path](?lemma=Vector.GetRepeat.eq.Get_Mod)
- [fin](?lemma=Vector.GetRepeat.eq.Get_Mod)
- [val](?lemma=Vector.GetRepeat.eq.Get_Mod)
-/
@[path, fin, val]
private lemma main
-- given
  (x : List.Vector α n)
  (k : Fin (m * n)) :
-- imply
  (x.repeat m)[k] = x[k % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simpa using k.isLt))) := by
-- proof
  let ⟨i, j, h_ij⟩ := Fin.Any_Eq_AddMul.of.Lt_Mul k.isLt
  unfold List.Vector.repeat
  simp [h_ij]
  simp [GetElem.getElem]
  rw [GetFlatten_AddMul.eq.Get.fin]
  simp [Nat.mod_eq_of_lt j.isLt]

/-- The function view of `GetRepeat`: the entry of the repeated function at `k` is its entry
at `k % n`. -/
@[path, Fun, val]
private lemma Fun
-- given
  (x : Fin n → α)
  (k : Fin (m * n)) :
-- imply
  Function.repeat x m k = x ⟨(k : ℕ) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simpa using k.isLt))⟩ := by
-- proof
  unfold Function.repeat Function.flatten Function.replicate
  apply congrArg x
  apply Fin.ext
  simp


-- created on 2025-09-24
-- updated on 2026-11-30
