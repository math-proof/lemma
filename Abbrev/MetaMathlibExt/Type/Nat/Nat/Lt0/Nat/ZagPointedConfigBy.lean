module
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part31
@[expose] public section


namespace MetaMathlibExt

abbrev ZagPointedConfigBy (n : ℕ) (hn : 0 < n) (k l : ℕ) :=
  {p : ZagPointedPlane n //
    p.order (zagBasePoint ⟨0, hn⟩) = zagBasePoint ⟨0, hn⟩ ∧
      cycleQuotientCount p.vertical = k ∧
      cycleQuotientCount (zagDiagonal p.order p.vertical) = l}

end MetaMathlibExt
