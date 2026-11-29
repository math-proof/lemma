import Lemma.Bool.And_Or.is.OrAndS
import Lemma.Hyperreal.InfiniteNeg.is.Infinite.Lt_0
import Lemma.Hyperreal.InfinitePos.is.Infinite.Gt_0
import Lemma.Hyperreal.Ne_0.of.Infinite
open Bool Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [comm](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [mp](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [mpr](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [mp.mt](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [mpr.mt](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
- [mpr.left](?lemma=Hyperreal.Infinite.is.InfinitePos.ou.InfiniteNeg)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt, mpr.left]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  x → ∞ ↔ x → +∞ ∨ x → -∞ := by
-- proof
  simp [InfinitePos.is.Infinite.Gt_0]
  simp [InfiniteNeg.is.Infinite.Lt_0]
  rw [OrAndS.is.And_Or]
  simp
  intro h
  have h := Ne_0.of.Infinite h
  aesop


-- created on 2025-12-26
