import Lemma.Hyperreal.Infinite.is.InfiniteAdd.NotInfinite
import Lemma.Int.Sub.eq.Add_Neg
open Hyperreal Int


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfiniteSub.NotInfinite)
- [comm](?lemma=Hyperreal.InfiniteSub.is.Infinite.NotInfinite)
- [mp](?lemma=Hyperreal.InfiniteSub.Infinite.NotInfinite)
- [mpr](?lemma=Hyperreal.Infinite.InfiniteSub.NotInfinite)
- [mp.mt](?lemma=Hyperreal.NotInfinite.NotInfiniteSub.NotInfinite)
- [mpr.mt](?lemma=Hyperreal.NotInfiniteSub.NotInfinite.NotInfinite)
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
  have := Infinite.is.InfiniteAdd.NotInfinite h (-y)
  rw [InfiniteNeg.is.Infinite] at this
  rwa [Sub.eq.Add_Neg]


-- created on 2025-12-20
-- updated on 2026-12-31
