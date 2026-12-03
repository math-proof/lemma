import Lemma.Rat.Eq_0.is.EqInv_0
import Lemma.Hyperreal.InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal
import Lemma.Hyperreal.EqSt_0.of.Infinitesimal
import Lemma.Hyperreal.StDiv.eq.InvStInv
import Lemma.Hyperreal.NotInfinitesimal.of.NeSt_0
open Hyperreal Rat ArchimedeanClass


@[path, mt]
private lemma left
  {a b : ℝ*}
-- given
  (h_st : stdPart (a / b) ≠ 0)
  (h : a → 0) :
-- imply
  b → 0 := by
-- proof
  by_contra h_b
  exact (NotInfinitesimal.of.NeSt_0 h_st)
    (InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal h h_b)

/--
attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.of.Infinitesimal.StDiv.ne.Zero)
- [mt](?lemma=Hyperreal.NotInfinitesimal.of.NotInfinitesimal.StDiv.ne.Zero)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h_st : stdPart (a / b) ≠ 0)
  (h : b → 0) :
-- imply
  a → 0 := by
-- proof
  rw [StDiv.eq.InvStInv] at h_st
  apply left (Ne_0.of.NeInv_0 h_st) h


-- created on 2025-12-16
