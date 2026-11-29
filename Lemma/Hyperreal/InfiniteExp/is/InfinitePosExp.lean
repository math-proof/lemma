import Instance.Analysis.SpecialFunctions.Logarithm
import Lemma.Hyperreal.InfinitePos.is.Infinite.Gt_0
import Lemma.Real.GtExp_0
open Hyperreal Real


@[path, comm, mp, mpr]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  x.exp → ∞ ↔ x.exp → +∞ := by
-- proof
  rw [InfinitePos.is.Infinite.Gt_0]
  have h : x.exp > 0 := GtExp_0 x
  constructor
  · intro hx
    exact ⟨hx, h⟩
  · rintro ⟨hx, _⟩
    exact hx


-- created on 2025-12-28
