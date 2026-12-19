import Lemma.Vector.GetAppend.eq.Get
open Vector


@[path]
private lemma main
  {a b : ℕ}
-- given
  (x : List.Vector α a)
  (y : List.Vector α b)
  (j : Fin (a + b)) :
-- imply
  (x ++ y)[j] = if h : (j : ℕ) < a then x[(j : ℕ)]'h else y[(j : ℕ) - a]'(by omega) := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [ValAppend.eq.AppendValS]
  split
  · rw [List.getElem_append_left (by simp_all)]
  ·
    rw [List.getElem_append_right (by simp_all)]
    simp

@[path]
private lemma Fun
  {a b : ℕ}
-- given
  (x : Fin a → α) (y : Fin b → α) (j : Fin (a + b)) :
-- imply
  (x ++ y) j = if h : j.val < a then x ⟨j.val, h⟩ else y ⟨j.val - a, by omega⟩ := by
-- proof
  obtain ⟨k, hk⟩ := j
  change Fin.append x y ⟨k, hk⟩ = _
  split
  ·
    rename_i h
    conv_lhs => rw [← Fin.castAdd_castLT b ⟨k, hk⟩ h, Fin.append_left]
    rfl
  ·
    rename_i h
    conv_lhs => rw [← Fin.natAdd_subNat_cast (i := ⟨k, hk⟩) (Nat.le_of_not_gt h), Fin.append_right]
    rfl


-- created on 2026-12-18
