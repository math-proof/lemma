module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part26
public import Structure.MetaMathlibExt.ZagResidualMarkedPlane.PermFin.PermFin.ZagMarkedTripleOrderVertical.Fin.ZagNontrivialAntiExceedanceOrderVerticalPoint.EqZagCycleMinPosOrderVerticalPointThirdMarked


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ZagierCyclicPermutationProduct.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Products of two cyclic permutations

This file proves Zagier's formula for the cycle-count distribution of the product of two
cyclic permutations. It also identifies unsigned Stirling numbers of the first kind with
permutations having a prescribed number of cycles, counting fixed points as cycles.
-/
namespace MetaMathlibExt

theorem zagResidualMarkedPlane_ext {n : ℕ}
    {p q : ZagResidualMarkedPlane n}
    (horder : p.order = q.order) (hvertical : p.vertical = q.vertical)
    (hmarked : HEq p.marked q.marked) (hpoint : p.point = q.point) : p = q := by
  cases p
  cases q
  simp_all

end MetaMathlibExt
