module
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part38
public import Abbrev.MetaMathlibExt.Type.Nat.Nat.Lt0.Nat
@[expose] public section


namespace MetaMathlibExt

abbrev ZagOddVerticalDecomposition
    (n : ℕ) (hn : 0 < n) (k : ℕ) : Type :=
  ZagVerticalFiber n hn k 1 ⊕
    Σ d : Fin n, ZagVerticalFiber n hn k (2 * d.val + 3)

end MetaMathlibExt
