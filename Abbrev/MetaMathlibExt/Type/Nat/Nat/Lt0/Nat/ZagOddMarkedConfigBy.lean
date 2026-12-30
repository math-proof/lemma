module
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part31
@[expose] public section


namespace MetaMathlibExt

abbrev ZagOddMarkedConfigBy (n : ℕ) (hn : 0 < n) (k l : ℕ) :=
  {q : ZagOddMarkedPlane n //
    q.order (zagBasePoint ⟨0, hn⟩) = zagBasePoint ⟨0, hn⟩ ∧
      cycleQuotientCount q.vertical =
        k + 2 * (q.marks.depth + 1) ∧
      cycleQuotientCount (zagDiagonal q.order q.vertical) = l}

end MetaMathlibExt
