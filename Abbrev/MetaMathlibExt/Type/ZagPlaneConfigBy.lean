module
public import Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part34
@[expose] public section


namespace MetaMathlibExt

abbrev ZagOriginalPoints {n : ℕ} {hn : 0 < n} {k l : ℕ}
    (q : ZagPlaneConfigBy n hn k l) :=
  {x : Fin n // zagNontrivialAntiExceedance q.1.1.1 q.1.2 x}

abbrev ZagReflectedPoints {n : ℕ} {hn : 0 < n} {k l : ℕ}
    (q : ZagPlaneConfigBy n hn k l) :=
  {x : Fin n // zagNontrivialAntiExceedance
    (zagReverseOrder hn q.1.1.1) (zagDiagonal q.1.1.1 q.1.2)⁻¹ x}

end MetaMathlibExt
