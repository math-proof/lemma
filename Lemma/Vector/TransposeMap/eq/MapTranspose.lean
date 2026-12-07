import Lemma.Vector.GetTranspose.eq.Get
open Vector


/--
attribute generated:
- [path](?lemma=Vector.TransposeMap.eq.MapTranspose)
- [comm](?lemma=Vector.MapTranspose.eq.TransposeMap)
-/
@[path, comm]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m)
  (f : α → β) :
-- imply
  (v.map (·.map f)).transpose = v.transpose.map (·.map f) := by
-- proof
  ext i j
  simp [GetTranspose.eq.Get.fin]

@[path, comm]
private lemma Fun
-- given
  (v : Fin m → Fin n → α)
  (f : α → β) :
-- imply
  Matrix.transpose (v.map (fun row : Fin n → α => Function.map row f)) =
    Function.map (Matrix.transpose v)
      (fun row : Fin m → α => Function.map row f) := by
-- proof
  funext i j
  rfl


-- created on 2026-08-07
-- updated on 2026-12-07
