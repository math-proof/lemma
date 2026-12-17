import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.NormedSpace.BanachStone


/--
[BanachStone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/BanachStone.lean)
-/
@[path]
private lemma main
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
-- given
  (e : LinearIsometryEquiv (RingHom.id ℝ) (ContinuousMap X ℝ) (ContinuousMap Y ℝ)) :
-- imply
  Nonempty (Homeomorph X Y) := by
-- proof
  apply FunctionalAnalysis.BanachStoneWanted.banachStone_real e


-- created on 2026-10-10
-- updated on 2026-12-17
