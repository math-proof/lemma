module
public import Structure.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding
@[expose] public section


/-- Weighted Sobolev→`C^j`₀ step (Melrose Prop. 10.4): if `⟨x⟩^k · f` lies in
`SobolevSpace n k` for every `k`, then `⟨x⟩^l · f` is a `C^j` function vanishing
at infinity together with all derivatives of order `≤ j`. -/
noncomputable def SobolevEmbedding.weightedSobolev_to_contDiffZeroAtInfty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ∀ k : ℕ, ∃ u : SobolevEmbedding.SobolevSpace n k,
      u.toFun = fun x => (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) * f x)
    (j l : ℕ) :
    { v : TestFunctions.ContDiffZeroAtInftyN n j //
      ∀ x, v.toZeroAtInftyContinuousMap x =
        (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ) * f x } := by
  -- upstream gap: closure of C₀^j under inverse Japanese-bracket powers,
  -- needed to lower the Sobolev weight exponent from k to l.
  sorry
