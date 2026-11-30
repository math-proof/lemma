import Lemma.Vector.GetMap.eq.UFnGet
open Vector


@[path]
private lemma main
  {s : List.Vector α n}
  {default : α} :
-- imply
  (s.map fun _ => default) = List.Vector.replicate n default := by
-- proof
  apply List.Vector.ext
  intro i
  simp

@[path]
private lemma Fun
  {s : Fin n → α}
  {default : α} :
-- imply
  (s.map fun _ => default) = Function.replicate n default :=
-- proof
  rfl


-- created on 2024-07-01
-- updated on 2026-11-30
