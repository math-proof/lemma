import Lemma.Vector.EqUnflattenFlatten
import Lemma.Vector.GetUnflatten.eq.Get_AddMul.of.Lt.Lt
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {X : List.Vector (List.Vector α n) m}
  {X' : List.Vector (List.Vector α n') m'}
-- given
  (h_n : n' = n)
  (h_m : m' = m)
  (h_i : i < m)
  (h_j : j < n)
  (h : X'.flatten ≃ X.flatten) :
-- imply
  have : i < m' := by rwa [h_m]
  have : j < n' := by rwa [h_n]
  X'[i, j] = X[i, j] := by
-- proof
  intro h_i h_j
  rw [← EqUnflattenFlatten X, ← EqUnflattenFlatten X']
  repeat rw [GetUnflatten.eq.Get_AddMul.of.Lt.Lt]
  simp [h_n]
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [Val.of.SEq h]

/-- The function view of `Get`: entries of flattened functions that are equal agree pointwise. -/
@[path]
private lemma Fun
  {X : Fin m → Fin n → α}
  {X' : Fin m' → Fin n' → α}
-- given
  (h_n : n' = n)
  (h_m : m' = m)
  (h : X'.flatten ＝ X.flatten)
  (i : Fin m')
  (j : Fin n') :
-- imply
  X'[i][j] = X[i.cast h_m][j.cast h_n] := by
-- proof
  subst h_n
  subst h_m
  obtain ⟨_, h_heq⟩ := h
  have h_eq : X'.flatten = X.flatten := eq_of_heq h_heq
  simpa [Function.flatten] using congrFun h_eq (finProdFinEquiv (i, j))


-- created on 2025-07-09
-- updated on 2026-12-09
