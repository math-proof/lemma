import Lemma.Hyperreal.Infinite.is.InfiniteAdd
import Lemma.Hyperreal.InfiniteSub
import Lemma.Int.Sub.eq.Add_Neg
open Hyperreal Int


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfiniteSub)
- [comm](?lemma=Hyperreal.Infinite.is.InfiniteSub)
- [mp](?lemma=Hyperreal.Infinite.is.InfiniteSub)
- [mpr](?lemma=Hyperreal.Infinite.is.InfiniteSub)
- [mp.mt](?lemma=Hyperreal.Infinite.is.InfiniteSub)
- [mpr.mt](?lemma=Hyperreal.Infinite.is.InfiniteSub)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
-- given
  (x : ℝ*)
  (r : ℝ) :
-- imply
  x → ∞ ↔ (x - r) → ∞ := by
-- proof
  simp [Infinite.is.InfiniteAdd x (-r)]
  rfl


@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma left
-- given
  (r : ℝ)
  (x : ℝ*) :
-- imply
  x → ∞ ↔ (r - x) → ∞ := by
-- proof
  simp [Infinite.is.InfiniteAdd x (-r)]
  rw [Add_Neg.eq.Sub]
  simp [InfiniteSub.comm]


-- created on 2025-12-11
-- updated on 2025-12-20
