import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector


/--
attribute generated:
- [path](?lemma=Vector.SplitAtMap.eq.MapSplitAt)
- [comm](?lemma=Vector.MapSplitAt.eq.SplitAtMap)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod)
  (d : ℕ)
  (f : α → β) :
-- imply
  (v.map f).splitAt d = (v.splitAt d).map (·.map f) := by
-- proof
  ext q r
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]

@[path, comm]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α)
  (d : ℕ)
  (f : α → β) :
-- imply
  (v.map f).splitAt d = (v.splitAt d).map (·.map f) := by
-- proof
  funext i j
  rfl


-- created on 2026-08-07
-- updated on 2026-12-08
