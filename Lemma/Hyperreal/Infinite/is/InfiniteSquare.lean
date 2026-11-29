import Lemma.Hyperreal.Infinite.is.InfinitePow
open Hyperreal


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
- [comm](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
- [mp](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
- [mpr](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
- [mp.mt](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
- [mpr.mt](?lemma=Hyperreal.Infinite.is.InfiniteSquare)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  x → ∞ ↔ x² → ∞ :=
-- proof
  Infinite.is.InfinitePow (n := 2) x


-- created on 2025-12-20
