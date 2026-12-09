import Lemma.Vector.EqFlattenUnflatten
import Lemma.Vector.Eq_MapRange_FunGet
open Vector


@[path]
private lemma main
  {v : List.Vector α (m * n)}
  {u : Fin m → List.Vector α n}
-- given
  (h : ∀ i : Fin m, v.unflatten[i] = u i) :
-- imply
  ((List.Vector.range m).map fun i => u i).flatten = v:= by
-- proof
  simp only [← h]
  rw [← Eq_MapRange_FunGet v.unflatten]
  apply EqFlattenUnflatten

@[path]
private lemma Fun
  {v : Fin (m * n) → α}
  {u : Fin m → Fin n → α}
-- given
  (h : ∀ i : Fin m, v.unflatten[i] = u[i]) :
-- imply
  Function.flatten (Function.map (Function.range m) u) = v := by
-- proof
  have h_u : u = fun i => v.unflatten[i] := by
    funext i
    exact (h i).symm
  rw [h_u]
  rw [← Eq_MapRange_FunGet.fun v.unflatten]
  exact EqFlattenUnflatten.fun v


-- created on 2025-11-11
-- updated on 2026-12-09
