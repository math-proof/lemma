import Lemma.Bool.SEq.is.Eq
import Lemma.Vector.EqFlattenMapRange.of.All_EqGetUnflatten
import Instance.HEqual.FunctionFin.FunctionFin
open Bool Vector


/--
attribute generated:
- [path](?lemma=Vector.EqFlattenMapRange.of.All_SEqArraySlice)
- [comm](?lemma=Vector.Eq_FlattenMapRange.of.All_SEqArraySlice)
-/
@[path, comm]
private lemma main
  {v : List.Vector α (m * n)}
  {u : Fin m → List.Vector α n}
-- given
  (h : ∀ i : Fin m, v.array_slice (i * n) n ≃ u i) :
-- imply
  ((List.Vector.range m).map fun i => u i).flatten = v := by
-- proof
  apply EqFlattenMapRange.of.All_EqGetUnflatten
  intro i
  have := GetUnflatten.as.ArraySlice v i
  have h := h i
  have h := this.trans h
  apply Eq.of.SEq h

@[path, comm]
private lemma Fun
  {v : Fin (m * n) → α}
  {u : Fin m → Fin n → α}
-- given
  (h : ∀ i : Fin m, v.array_slice (i * n) n ＝ u[i]) :
-- imply
  Function.flatten (Function.map (Function.range m) u) = v := by
-- proof
  apply EqFlattenMapRange.of.All_EqGetUnflatten.fun
  intro i
  apply eq_of_heq
  exact (GetUnflatten.as.ArraySlice.fun v i).2.trans
    (h i).2


-- created on 2025-11-11
-- updated on 2026-12-09
