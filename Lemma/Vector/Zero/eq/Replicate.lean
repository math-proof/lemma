module
public import Theorem.Data.Vector.Basic
public section


/--
attribute generated:
- [path](?lemma=Vector.Zero.eq.Replicate)
- [comm](?lemma=Vector.Replicate.eq.Zero)
-/
@[path, comm]
private lemma main
  [Zero α] :
-- imply
  (0 : List.Vector α n) = List.Vector.replicate n 0 :=
-- proof
  rfl

@[path]
private lemma Fun
  [Zero α] :
-- imply
  (0 : Fin n → α) = Function.replicate n 0 :=
-- proof
  rfl


-- created on 2025-06-22
-- updated on 2026-12-01
