import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.GetIndices.eq.Add
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetIndices.eq.Add.of.Lt)
- [fin](?lemma=Vector.GetIndices.eq.Add.of.Lt)
-/
@[path, fin]
private lemma main
  {j n i : ℕ}
-- given
  (h : i < (⟨j, (n + j : ℕ), 1⟩ : Slice).length (n + j)) :
-- imply
  (List.Vector.indices ⟨j, (n + j : ℕ), 1⟩ (n + j))[i] = (i : ℕ) + j := by
-- proof
  let i : Fin _ := ⟨i, h⟩
  have := GetIndices.eq.Add j n i
  assumption

@[path, Fun]
private lemma Fun
  {j n i : ℕ}
-- given
  (h : i < (⟨j, (n + j : ℕ), 1⟩ : Slice).length (n + j)) :
-- imply
  (Slice.indices ⟨j, (n + j : ℕ), 1⟩ (n + j))[i] = (i : ℕ) + j := by
-- proof
  let i' : Fin _ := ⟨i, h⟩
  have := GetIndices.eq.Add j n i'
  simpa [Slice.indices, GetElem.getElem] using this


-- created on 2025-05-28
-- updated on 2026-11-30
