/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ZagierCyclicPermutationProduct.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part24
@[expose] public section


namespace MetaMathlibExt

structure ZagPointedPlane (n : ℕ) where
  order : Equiv.Perm (Fin n)
  vertical : Equiv.Perm (Fin n)
  point : Fin n
  point_property : zagNontrivialAntiExceedance order vertical point

end MetaMathlibExt
