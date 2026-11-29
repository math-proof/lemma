import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun


/--
attribute generated:
- [path](?lemma=Vector.Get.of.Eq)
- [fin](?lemma=Vector.Get.of.Eq)
-/
@[path, fin]
private lemma main
  {a b : List.Vector α n}
-- given
  (h : a = b)
  (i : Fin n) :
-- imply
  a[i] = b[i] := by
-- proof
  rw [h]

@[path, Fun]
private lemma Fun
  {a b : Fin n → α}
-- given
  (h : a = b)
  (i : Fin n) :
-- imply
  a[i] = b[i] := by
-- proof
  rw [h]


-- created on 2025-09-23
-- updated on 2026-11-29
