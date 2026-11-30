import Lemma.Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt.Eq)
- [fin](?lemma=Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt.Eq)
-/
@[path, fin]
private lemma main
-- given
  (h_n : n' = n)
  (h_i : i < m)
  (h_j : j < n)
  (v : List.Vector (List.Vector α n) m) :
-- imply
  v.flatten[i * n' + j]'(by simp_all [AddMul.lt.Mul.of.Lt.Lt h_i h_j]) = v[i, j] := by
-- proof
  subst h_n
  apply GetFlatten_AddMul.eq.Get.of.Lt.Lt h_i h_j

/-- The function view of `GetFlatten_AddMul`: reading the flattened function at the paired index
is reading the matrix at the pair. -/
@[path, Fun]
private lemma Fun
-- given
  (i : Fin m)
  (j : Fin n)
  (v : Fin m → Fin n → α) :
-- imply
  Function.flatten v (finProdFinEquiv (i, j)) = v i j := by
-- proof
  simp only [Function.flatten, Equiv.symm_apply_apply]


-- created on 2026-04-24
-- updated on 2026-11-30
