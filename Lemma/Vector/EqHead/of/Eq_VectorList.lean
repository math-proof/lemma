import Instance.Data.Vector.Vector
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


@[path]
private lemma main
  {v : List.Vector α 1}
-- given
  (h : v = ⟨[v₀], by simp⟩) :
-- imply
  v.head = v₀ := by
-- proof
  subst h
  simp [List.Vector.head]

@[path]
private lemma Fun
  {v : Fin 1 → α}
-- given
  (h : v = fun _ => v₀) :
-- imply
  v[0] = v₀ := by
-- proof
  subst h
  simp


-- created on 2026-04-24
-- updated on 2026-11-29
