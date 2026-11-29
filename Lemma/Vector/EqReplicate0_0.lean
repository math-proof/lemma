import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Zero α]
-- given
  (x : α) :
-- imply
  List.Vector.replicate 0 x = 0 := by
-- proof
  ext i
  exact Fin.elim0 i

@[path]
private lemma Fun
  [Zero α]
-- given
  (x : α) :
-- imply
  Function.replicate 0 x = 0 := by
-- proof
  ext i
  exact Fin.elim0 i


-- created on 2026-07-12
-- updated on 2026-11-29
