module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part24
public import Structure.MetaMathlibExt.ZagPointedPlane.PermFin.PermFin.Fin.ZagNontrivialAntiExceedanceOrderVerticalPoint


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

theorem zagPointedPlane_ext {n : ℕ} {p q : ZagPointedPlane n}
    (horder : p.order = q.order) (hvertical : p.vertical = q.vertical)
    (hpoint : p.point = q.point) : p = q := by
  cases p
  cases q
  simp_all

end MetaMathlibExt
