import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Fin.Eq_Fin.of.EqVal
import Lemma.Vector.EqGetReplicate
import Lemma.Vector.GetFlatten_AddMul.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Fin Vector


/--
attribute generated:
- [path](?lemma=Vector.SEqRepeat_1)
- [cast](?lemma=Vector.Repeat_1.eq.Cast)
- [subst 1](?lemma=Vector.SEqRepeat_1.of.Eq_1)
-/
@[path, cast, subst 1]
private lemma main
-- given
  (x : List.Vector α m) :
-- imply
  x.repeat 1 ≃ x := by
-- proof
  unfold List.Vector.repeat
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
    have h_qr := Eq_Fin.of.EqVal h_qr
    rw [h_qr]
    rw [GetFlatten_AddMul.eq.Get.fin]
    rw [EqGetReplicate]
    simp
  ·
    simp

/-- The function view of `SEqRepeat_1`: repeating a function once is the function itself. -/
@[path, cast]
private lemma Fun
-- given
  (x : Fin m → α) :
-- imply
  SEq (Vector := fun k => Fin k → α) (x.repeat 1) x := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fun (h_n := by simp)
  intro i
  have hi : (i : ℕ) < m := by
    have := i.isLt
    simpa using this
  show x.repeat 1 i = x ⟨(i : ℕ), hi⟩
  unfold Function.repeat Function.flatten Function.replicate
  apply congrArg x
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]


-- created on 2026-01-10
-- updated on 2026-12-12
