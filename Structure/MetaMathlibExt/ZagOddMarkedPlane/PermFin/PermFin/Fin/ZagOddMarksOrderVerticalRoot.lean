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
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part27
public import Instance.Fintype.Brace_EqFDivZagOddMarks
@[expose] public section


namespace MetaMathlibExt

structure ZagOddMarkedPlane (n : ℕ) where
  order : Equiv.Perm (Fin n)
  vertical : Equiv.Perm (Fin n)
  root : Fin n
  marks : ZagOddMarks order vertical root

end MetaMathlibExt
