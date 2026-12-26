module
public import Theorem.Probability.Process.StochasticProcess
@[expose] public section


section

variable {S : Type u} [Fintype S]

instance : IsClosed (Simplex S) := by
  let E := l1Space S
  have h1 : IsClosed {f : E | ∀ s, 0 ≤ WithLp.ofLp f s} := by
    have hcl (s : S) : IsClosed {f : E | 0 ≤ WithLp.ofLp f s} := by
      have hev := continuous_coord (S := S) s
      have half : IsClosed {x : ℝ | 0 ≤ x} := isClosed_le continuous_const continuous_id
      simpa [Set.preimage] using half.preimage hev
    simpa [Set.ofPred_forall] using isClosed_iInter hcl
  have h2 : IsClosed {f : E | (∑ s, WithLp.ofLp f s) = 1} := by
    have hsum : Continuous fun f : E => ∑ s, WithLp.ofLp f s :=
      continuous_finsetSum (s := (Finset.univ : Finset S))
        fun s _ => continuous_coord (S := S) s
    have htarget : IsClosed ({x : ℝ | x = 1} : Set ℝ) := by simp
    simpa [Set.preimage] using htarget.preimage hsum
  have hinter := IsClosed.inter h1 h2
  convert hinter using 1
  ext f
  constructor
  · intro hf
    exact ⟨hf.nonneg, hf.rowsum⟩
  · intro ⟨hnonneg, hsum⟩
    exact ⟨hnonneg, hsum⟩

end
