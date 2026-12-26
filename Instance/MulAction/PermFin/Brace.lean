module
public import Theorem.Combinatorics.Enumerative.InclusionExclusion1
@[expose] public section


namespace AlgebraicCombinatorics.InclusionExclusion

/-- Action of `Perm (Fin n)` on surjective functions `Fin m → Fin n` by post-composition. -/
instance permActionOnSurj (m n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) {f : Fin m → Fin n // Function.Surjective f} where
  smul σ f := ⟨σ • f.val, surjective_smul σ f.prop⟩
  one_smul f := by ext; simp [HSMul.hSMul, SMul.smul]
  mul_smul σ τ f := by ext; simp [HSMul.hSMul, SMul.smul]

end AlgebraicCombinatorics.InclusionExclusion
