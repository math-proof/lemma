module
public import Lemma.List.DropTake.eq.ListGet.of.GtLength
open List


/--
attribute generated:
- [path](?lemma=List.DropTake.eq.ListGet)
- [fin](?lemma=List.DropTake.eq.ListGet.fin)
-/
@[path, fin]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length) :
-- imply
  (s.take (i + 1)).drop i = [s[i]'(i.isLt)] :=
-- proof
  DropTake.eq.ListGet.of.GtLength i.isLt


-- created on 2025-10-27
-- updated on 2026-12-05