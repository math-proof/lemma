module
public import Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct
@[expose] public section


namespace MetaMathlibExt

abbrev ZagMarkedDepthDecomposition
    (n : ℕ) (hn : 0 < n) (k l : ℕ) : Type :=
  Σ d : Fin n,
    Σ q : ZagPlaneConfigBy n hn (k + 2 * (d.val + 1)) l,
      {m : Σ root, ZagOddMarks q.1.1.1 q.1.2 root //
        m.2.depth = d.val}

end MetaMathlibExt
