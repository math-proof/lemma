module
public import Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part7
@[expose] public section


namespace MetaMathlibExt

abbrev ZagVerticalFiber
    (n : ℕ) (hn : 0 < n) (k j : ℕ) :=
  {q : ZagPlaneConfigDiagonal n hn k //
    cycleQuotientCount q.1.2 = j}

end MetaMathlibExt
