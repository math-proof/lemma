import Lemma.Vector.GetFlatten_AddMul.eq.Get
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.GetFlatten.eq.Get.of.Eq_AddMul)
- [fin](?lemma=Vector.GetFlatten.eq.Get.of.Eq_AddMul)
- [val](?lemma=Vector.GetFlatten.eq.Get.of.Eq_AddMul)
-/
@[path, fin, val]
private lemma main
  {i : Fin m}
  {j : Fin n}
-- given
  (h_t : t = i * n + j)
  (v : List.Vector (List.Vector α n) m) :
-- imply
  v.flatten[t]'(by convert AddMul.lt.Mul i j) = v[i, j] := by
-- proof
  simp [h_t]
  apply GetFlatten_AddMul.eq.Get

/-- The function view of `GetFlatten.eq.Get.of.Eq_AddMul`: reading the flattened function at the
paired index is reading the matrix at the pair. -/
@[path, Fun, val]
private lemma Fun
  {i : Fin m}
  {j : Fin n}
-- given
  (h_t : t = i * n + j)
  (v : Fin m → Fin n → α) :
-- imply
  v.flatten[t]'(by convert AddMul.lt.Mul i j) = v[i][j] := by
-- proof
  have h_k : (⟨t, by convert AddMul.lt.Mul i j⟩ : Fin (m * n)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [h_t]
    ring
  simp [h_k, Function.flatten, Equiv.symm_apply_apply]


-- created on 2025-07-06
-- updated on 2026-11-30
