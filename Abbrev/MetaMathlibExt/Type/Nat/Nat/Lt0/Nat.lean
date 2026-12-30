module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Theorem.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part39
public import Abbrev.MetaMathlibExt.Type.Nat.Lt0.Nat.ZagPlaneConfigDiagonal
@[expose] public section


namespace MetaMathlibExt

abbrev ZagVerticalFiber
    (n : ℕ) (hn : 0 < n) (k j : ℕ) :=
  {q : ZagPlaneConfigDiagonal n hn k //
    cycleQuotientCount q.1.2 = j}

end MetaMathlibExt
