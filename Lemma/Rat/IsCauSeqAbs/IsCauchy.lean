module
public import Mathlib
public import Theorem.Analysis.Section_5_6.Part2
public import Theorem.Analysis.Section_5_epilogue.Part4
public section


namespace Chapter5

-- Conversion between the notions of Cauchy sequences
theorem Sequence.IsCauchy.to_IsCauSeq {a: ℕ → ℚ} (ha: IsCauchy a) : IsCauSeq _root_.abs a :=
  fun ε hε ↦ ((Sequence.IsCauchy.coe a).mp ha (ε / 2) (half_pos hε)).elim fun N hN ↦
    ⟨N, fun j hj ↦ (hN j hj N le_rfl).trans_lt (half_lt_self hε)⟩

end Chapter5


-- created on 2027-01-02
