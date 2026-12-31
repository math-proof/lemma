module
public import Def.NumberTheory.RothAuxiliary.Part5
@[expose] public section


namespace MathlibExt.NumberTheory.RothAuxiliary

abbrev RothLowIndex {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :=
  {i : RothBox r // i ∈ rothLowIndices r γ}

end MathlibExt.NumberTheory.RothAuxiliary
