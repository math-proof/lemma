import Lemma.Hyperreal.Infinite.is.InfiniteAdd.of.NotInfinite
import Lemma.Int.Sub.eq.Add_Neg
open Hyperreal Int


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
- [comm](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
- [mp](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
- [mpr](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
- [mp.mt](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
- [mpr.mt](?lemma=Hyperreal.Infinite.is.InfiniteSub.of.NotInfinite)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → ∞)
  (y : ℝ*) :
-- imply
  y → ∞ ↔ (x - y) → ∞ := by
-- proof
  have := Infinite.is.InfiniteAdd.of.NotInfinite h (-y)
  rw [InfiniteNeg.is.Infinite] at this
  rwa [Sub.eq.Add_Neg]


-- created on 2025-12-20
