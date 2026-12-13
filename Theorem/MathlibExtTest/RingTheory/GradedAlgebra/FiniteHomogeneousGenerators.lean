/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/FiniteHomogeneousGenerators.lean -/
module

public import Lemma.Int.GradedAlgebra.FiniteHomogeneousGenerators
open MetaMathlibExt Int

public section

#check @Int.GradedAlgebra.FiniteHomogeneousGenerators


example (K : Type*) [Field K] (n : ℕ) (M : Type*)
  [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M] [Module K M]
  (targetGraded : MetaMathlibExt.MultigradedPolynomialModule K n M)
  [Module.Finite (MvPolynomial (Fin n) K) M] :
    ∃ s : Finset M,
      (∀ m ∈ s, ∃ α : Fin n →₀ Int, m ∈ targetGraded.component α) ∧
      Submodule.span (MvPolynomial (Fin n) K) (s : Set M) = ⊤ :=
  Int.GradedAlgebra.FiniteHomogeneousGenerators (g := targetGraded)

