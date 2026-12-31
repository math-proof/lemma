module
public import Theorem.Analysis.Section_3_5.Part8
@[expose] public section


namespace Chapter3

@[coe]
noncomputable abbrev SetTheory.Set.Fin.toNat [SetTheory] {n:ℕ} (i: Fin n) : ℕ := (mem_Fin' i).choose

end Chapter3
