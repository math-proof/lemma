import Lemma.Vector.EqGetRange.of.Lt
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetTranspose.eq.Get)
- [fin](?lemma=Vector.GetTranspose.eq.Get.fin)
- [val](?lemma=Vector.GetTranspose.eq.Get.val)
-/
@[path, fin, val]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m)
  (i : Fin m)
  (j : Fin n) :
-- imply
  v.transpose[j, i] = v[i, j] := by
-- proof
  unfold List.Vector.transpose
  simp [EqGetRange.of.Lt]

@[path, Fun, val]
private lemma Fun
-- given
  (v : Fin m → Fin n → α)
  (i : Fin m)
  (j : Fin n) :
-- imply
  Matrix.transpose v j i = v i j := by
-- proof
  rfl


-- created on 2025-06-15
-- updated on 2026-12-03
