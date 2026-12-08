import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Vector.GetFlatten_AddMul.eq.Get
import Lemma.Vector.GetVal.eq.Get.of.Lt
open Fin Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.FlattenMap.eq.MapFlatten)
- [comm](?lemma=Vector.MapFlatten.eq.FlattenMap)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (v : List.Vector (List.Vector α n) m) :
-- imply
  (v.map (·.map f)).flatten = v.flatten.map f := by
-- proof
  ext k
  obtain ⟨i, j, h_eq⟩ := Fin.Any_Eq_AddMul.of.Lt_Mul k.isLt
  have hk := k.isLt
  simp [List.Vector.get]
  rw [GetVal.eq.Get.of.Lt hk]
  rw [GetVal.eq.Get.of.Lt hk]
  simp [h_eq]
  simp [GetFlatten_AddMul.eq.Get]

@[path, comm]
private lemma Fun
  {f : α → β}
-- given
  (v : Fin m → Fin n → α) :
-- imply
  (v.map (·.map f)).flatten = v.flatten.map f := by
-- proof
  funext k
  rfl


-- created on 2026-08-07
-- updated on 2026-12-08
