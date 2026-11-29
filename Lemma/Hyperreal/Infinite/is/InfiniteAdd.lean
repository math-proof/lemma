import Lemma.Hyperreal.Infinite.is.InfiniteAdd.of.NotInfinite
import Lemma.Hyperreal.NotInfinite
open Hyperreal Nat


private lemma mp
  {x : ℝ*}
-- given
  (h : x → ∞)
  (r : ℝ) :
-- imply
  (x + r) → ∞ := by
-- proof
  rw [Add.comm]
  apply InfiniteAdd.of.Infinite.NotInfinite _ h
  apply NotInfinite


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
- [comm](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
- [mp](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
- [mpr](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
- [mp.mt](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
- [mpr.mt](?lemma=Hyperreal.Infinite.is.InfiniteAdd)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
-- given
  (x : ℝ*)
  (r : ℝ) :
-- imply
  x → ∞ ↔ (x + r) → ∞ := by
-- proof
  constructor <;>
    intro h
  ·
    apply mp h
  ·
    have h := mp h (-r)
    simp at h
    exact h


@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma left
-- given
  (r : ℝ)
  (x : ℝ*) :
-- imply
  x → ∞ ↔ (r + x) → ∞:= by
-- proof
  rw [Add.comm]
  apply main


-- created on 2025-12-11
-- updated on 2025-12-19
