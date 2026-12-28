module
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part27
@[expose] public section


namespace MetaMathlibExt

noncomputable instance zagOddMarksDepthFintype {n : ℕ}
    (e π : Equiv.Perm (Fin n)) (d : ℕ) :
    Fintype {q : Σ root, ZagOddMarks e π root // q.2.depth = d} :=
  Fintype.ofEquiv
    {s : Finset (Fin n) //
      s ∈ (zagCycleMinima e π).powersetCard (2 * d + 3)}
    (zagOddMarksDepthEquivPowerset e π d).symm

end MetaMathlibExt
