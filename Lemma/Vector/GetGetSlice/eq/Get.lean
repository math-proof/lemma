import Theorem.Nat.AddMul.lt.Mul
import Lemma.Vector.GetIndices.eq.AddMul
open List Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.GetGetSlice.eq.Get)
- [fin](?lemma=Vector.GetGetSlice.eq.Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (v : List.Vector α (m * n))
  (i : Fin m)
  (j : Fin n) :
-- imply
  v[j : m * n:n][i]'(by simp [EqLengthSlice_Mul]) = v[i * n + j]'(AddMul.lt.Mul i j) := by
-- proof
  unfold List.Vector.getSlice
  simp [GetElem.getElem]
  apply congrArg
  simp [List.Vector.length]
  have := GetIndices.eq.AddMul i j
  aesop

/--
attribute generated:
- [path](?lemma=Vector.GetGetSlice.eq.Get)
- [Fun](?lemma=Vector.GetGetSlice.eq.Get.fun)
-/
@[path, Fun]
private lemma Fun
-- given
  (v : Fin (m * n) → α)
  (i : Fin m)
  (j : Fin n) :
-- imply
  v[j : m * n:n][i.val]'(by simp [EqLengthSlice_Mul]) =
    v[i * n + j]'(AddMul.lt.Mul i j) := by
-- proof
  unfold Function.getSliceFin
  simp [GetElem.getElem]
  apply congrArg
  simp [Slice.indices]
  apply Fin.ext (GetIndices.eq.AddMul.fun i j)


-- created on 2025-11-14
-- updated on 2026-12-03
