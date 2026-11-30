import Def.Data.Vector.Basic
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.MapMap.eq.Map_Comp)
- [comm](?lemma=Vector.MapMap.eq.Map_Comp)
-/
@[path, comm]
private lemma main
-- given
  (l : List.Vector α n)
  (g : β → γ)
  (f : α → β) :
-- imply
  (l.map f).map g = l.map (g ∘ f) := by
-- proof
  aesop

@[path, comm, Fun]
private lemma Fun
-- given
  (l : Fin n → α)
  (g : β → γ)
  (f : α → β) :
-- imply
  (l.map f).map g = l.map (g ∘ f) := by
-- proof
  ext i
  simp [Function.map]


-- created on 2025-09-24
-- updated on 2026-11-29
