import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun
import Def.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.GetVal.eq.Get)
- [fin](?lemma=Vector.GetVal.eq.Get)
-/
@[path, fin]
private lemma main
-- given
  (v : List.Vector α n)
  (i : Fin n) :
-- imply
  v.val[i] = v[i] :=
-- proof
  rfl

@[path, Fun]
private lemma Fun
-- given
  (v : Fin n → α)
  (i : Fin n) :
-- imply
  v.val[i]'(by simp [Function.val]) = v[i] := by
-- proof
  simp [Function.val]


-- created on 2025-05-27
-- updated on 2026-11-29
