import Lemma.Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal
open Hyperreal ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.EqStdPart_0.NotInfinite)
- [mt](?lemma=Hyperreal.NeStdPart_0.NotInfinitesimal.NotInfinite)
- [mt 1](?lemma=Hyperreal.Infinite.EqStdPart_0.NotInfinitesimal)
-/
@[path, mt, mt 1]
private lemma main
  {x : ℝ*}
-- given
  (h_infty : ¬x → ∞)
  (h : stdPart x = 0) :
-- imply
  x → 0 := by
-- proof
  rw [EqSt_0.is.Infinite.ou.Infinitesimal] at h
  simp [h_infty] at h
  assumption


-- created on 2026-07-26
-- updated on 2026-12-31
