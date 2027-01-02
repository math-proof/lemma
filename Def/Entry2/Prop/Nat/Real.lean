module
public import Def.Analysis.SpecialFunctions.Part1Ch9Entry2.Part7
@[expose] public section


def Ramanujan.Part1Ch9.Entry2.entry2Q (a : ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ Set.Ico (0 : ℝ) Real.pi,
    (Even r → HasSum (Ramanujan.Part1Ch9.Entry2.chapter9Entry2CosineTerm r a x) (Ramanujan.Part1Ch9.Entry2.entry2Pcos r a x)) ∧
      (Odd r → HasSum (Ramanujan.Part1Ch9.Entry2.chapter9Entry2SineTerm r a x) (Ramanujan.Part1Ch9.Entry2.entry2Psin r a x))
