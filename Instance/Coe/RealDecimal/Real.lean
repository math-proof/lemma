module
public import Inductive.Analysis.Appendix_B_2
@[expose] public section


namespace AppendixB

noncomputable instance RealDecimal.instCoeReal : Coe RealDecimal ℝ where
  coe := fun d ↦ match d with
    | RealDecimal.pos d => d.toNNReal
    | RealDecimal.neg d => -(d.toNNReal:ℝ)

end AppendixB
