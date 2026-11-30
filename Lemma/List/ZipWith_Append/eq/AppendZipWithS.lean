module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.EqAppendTake__Drop
public import Lemma.List.ZipWith_AppendS.eq.AppendZipWithS.of.Length
open List
public section


@[path]
private lemma main
  {s s' : List α}
-- given
  (f : α → α → γ) :
-- imply
  List.zipWith f (s.take i ++ s') s = List.zipWith f (s.take i) (s.take i) ++ List.zipWith f s' (s.drop i) := by
-- proof
  conv_lhs =>
    arg 3
    rw [← EqAppendTake__Drop s i]
  rw [ZipWith_AppendS.eq.AppendZipWithS.of.Length]
  rfl


-- created on 2026-01-11
-- updated on 2026-11-29
