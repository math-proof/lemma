module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
public import Lemma.Int.GradedAlgebra.MultigradedPoincareCoefficients
open MetaMathlibExt


public section

namespace MetaMathlibExt

/--
[multigradedPoincarePolynomial_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/GradedAlgebra/MultigradedPoincarePolynomial.lean)
-/
@[path]
theorem multigradedPoincarePolynomial_coeff
  {K : Type u} [Field K]
  {n : ℕ}
  {M : Type u} [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M] [Module K M]
  {targetGraded : MultigradedPolynomialModule K n M}
  {resolution : CategoryTheory.ProjectiveResolution (ModuleCat.of (MvPolynomial (Fin n) K) M)}
  {ι : ℕ → Type u}
  {res : MultigradedFreeResolution K n M targetGraded resolution ι}
  {data : MultigradedBaseChange targetGraded resolution ι res}
  {bound i : ℕ}
  {α : Fin n →₀ Int}
-- given
  (finiteBasis : ∀ i, Finite (ι i))
  (emptyAbove : ∀ i, bound < i → IsEmpty (ι i)) :
-- imply
  (multigradedPoincarePolynomial data bound finiteBasis emptyAbove).coeff (i, α) =
    multigradedBettiNumber data α i := by
-- proof
  unfold multigradedPoincarePolynomial
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
  exact Int.GradedAlgebra.MultigradedPoincareCoefficients.main (data := data) (i := i) (α := α)

end MetaMathlibExt


-- created on 2026-10-20
-- updated on 2026-10-26
