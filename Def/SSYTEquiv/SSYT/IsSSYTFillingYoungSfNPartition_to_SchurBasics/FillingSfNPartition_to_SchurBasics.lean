module
public import Theorem.Combinatorics.Young.SSYTEquiv
@[expose] public section


namespace SSYTEquiv

/-- Convert a Filling (satisfying SSYT conditions) to a SymmetricFunctions.SSYT. -/
def filling_to_sfSSYT {N : ℕ} [NeZero N] {lam : SymmetricFunctions.NPartition N}
    (f : Filling (sfNPartition_to_SchurBasics lam))
    (hf : isSSYTFillingYoung (sfNPartition_to_SchurBasics lam) f) :
    SymmetricFunctions.SSYT lam := {
  entries := fun i j => f ⟨(i, j.val), by
    simp only [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts]
    exact j.isLt⟩,
  rowWeak := fun i j k hjk => by
    have hj_mem : (i, j.val) ∈ (sfNPartition_to_SchurBasics lam).youngDiagram := by
      simp only [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts]
      exact Nat.lt_of_le_of_lt hjk k.isLt
    have hk_mem : (i, k.val) ∈ (sfNPartition_to_SchurBasics lam).youngDiagram := by
      simp only [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts]
      exact k.isLt
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · exact hf.1 ⟨(i, j.val), hj_mem⟩ ⟨(i, k.val), hk_mem⟩ rfl hlt
    · have hj_eq_k : j = k := Fin.ext heq
      rw [hj_eq_k],
  colStrict := fun i hi j hj => by
    have hj_lt : j.val < lam.parts ⟨i.val + 1, hi⟩ := hj
    have hj_i : j.val < lam.parts i := Nat.lt_of_lt_of_le hj_lt (lam.weaklyDecreasing i ⟨i.val + 1, hi⟩ (by simp [Fin.le_def]))
    have hc1 : ((i, j.val) : Fin N × ℕ) ∈ (sfNPartition_to_SchurBasics lam).youngDiagram := by
      simp only [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts]
      exact hj_i
    have hc2 : ((⟨i.val + 1, hi⟩, j.val) : Fin N × ℕ) ∈ (sfNPartition_to_SchurBasics lam).youngDiagram := by
      simp only [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts]
      exact hj_lt
    exact hf.2 ⟨(i, j.val), hc1⟩ ⟨(⟨i.val + 1, hi⟩, j.val), hc2⟩ rfl (by simp [Fin.lt_def]),

  }

end SSYTEquiv
