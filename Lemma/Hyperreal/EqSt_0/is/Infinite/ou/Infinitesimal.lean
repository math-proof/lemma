import Def.Analysis.Real.Limits.Basic
import Lemma.Bool.Iff.is.IffNotS
open Bool ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
- [comm](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
- [mp](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
- [mpr](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
- [mp.mt](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
- [mpr.mt](?lemma=Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  stdPart x = 0 ↔ x → ∞ ∨ x → 0 := by
-- proof
  rw [Iff.is.IffNotS]
  simp


-- created on 2025-12-18
