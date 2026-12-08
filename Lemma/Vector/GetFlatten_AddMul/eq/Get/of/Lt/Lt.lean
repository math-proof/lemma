import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Vector.GetFlatten_AddMul.eq.Get
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt)
- [fin](?lemma=Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h_i : i < m)
  (h_j : j < n)
  (v : List.Vector (List.Vector α n) m) :
-- imply
  v.flatten[i * n + j]'(AddMul.lt.Mul.of.Lt.Lt h_i h_j) = v[i, j] :=
-- proof
  GetFlatten_AddMul.eq.Get v ⟨i, h_i⟩ ⟨j, h_j⟩

@[path, Fun]
private lemma Fun
-- given
  (h_i : i < m)
  (h_j : j < n)
  (v : Fin m → Fin n → α) :
-- imply
  v.flatten[i * n + j]'(AddMul.lt.Mul.of.Lt.Lt h_i h_j) = v[i][j] :=
-- proof
  GetFlatten_AddMul.eq.Get.fun v ⟨i, h_i⟩ ⟨j, h_j⟩


-- created on 2025-07-09
-- updated on 2026-12-08
