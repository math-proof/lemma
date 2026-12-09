import Lemma.Vector.EqFlattenUnflatten
import Lemma.Vector.Eq.of.Flatten
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqUnflattenFlatten)
- [comm](?lemma=Vector.Eq_UnflattenFlatten)
-/
@[path, comm]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m) :
-- imply
  v.flatten.unflatten = v := by
-- proof
  apply Eq.of.Flatten
  apply EqFlattenUnflatten

/-- The function view of `EqUnflattenFlatten`: unflattening after flattening is the identity. -/
@[path, comm, Fun]
private lemma Fun
-- given
  (v : Fin m → Fin n → α) :
-- imply
  Function.unflatten v.flatten = v := by
-- proof
  funext i j
  simp [Function.unflatten, Function.flatten]


-- created on 2025-05-31
-- updated on 2026-12-09
