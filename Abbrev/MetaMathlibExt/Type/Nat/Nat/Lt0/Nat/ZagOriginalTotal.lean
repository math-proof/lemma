module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part36
public import Abbrev.MetaMathlibExt.Type.ZagPlaneConfigBy
@[expose] public section


namespace MetaMathlibExt

abbrev ZagOriginalTotal (n : ℕ) (hn : 0 < n) (k l : ℕ) :=
  Σ q : ZagPlaneConfigBy n hn k l, ZagOriginalPoints q

end MetaMathlibExt
