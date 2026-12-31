import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.EllipticCurves.code.HilbertClassPolynomial.Part2
open Polynomial Classical


/--
[CMjInvariants_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma CMjInvariants_nonempty
  {D : ℤ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (CMjInvariants D hD).Nonempty := by
-- proof
  sorry
private lemma hilbertClassPoly_monic
  {D : ℤ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (hilbertClassPoly D hD).Monic :=
-- proof
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/--
[hilbertClassPoly_natDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma hilbertClassPoly_natDegree
  {D : ℤ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (hilbertClassPoly D hD).natDegree = (CMjInvariants D hD).card := by
-- proof
  rw [hilbertClassPoly, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C j)]
  simp

/--
[coeff_prod_X_sub_C_isIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma coeff_prod_X_sub_C_isIntegral
  {s : Finset ℂ}
  {n : ℕ}
-- given
  (hint : ∀ j ∈ s, IsIntegral ℤ j) :
-- imply
  IsIntegral ℤ ((s.prod (fun j => X - C j)).coeff n) := by
-- proof
  sorry
private lemma hilbertClassPoly_eval_eq_zero
  {D : ℤ}
  {j : ℂ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D)
  (hj : j ∈ CMjInvariants D hD) :
-- imply
  Polynomial.eval j (hilbertClassPoly D hD) = 0 := by
-- proof
  rw [hilbertClassPoly]
  simp only [eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨j, hj, by simp⟩

/--
[hilbertClassPoly_isRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma hilbertClassPoly_isRoot
  {D : ℤ}
  {j : ℂ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D)
  (hj : j ∈ CMjInvariants D hD) :
-- imply
  (hilbertClassPoly D hD).IsRoot j :=
-- proof
  sorry
private lemma hilbertClassPoly_isRoot_iff
  {D : ℤ}
  {z : ℂ}
-- given
  (hD : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (hilbertClassPoly D hD).IsRoot z ↔ z ∈ CMjInvariants D hD := by
-- proof
  simp only [hilbertClassPoly, IsRoot, eval_prod, Finset.prod_eq_zero_iff,
    eval_sub, eval_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro h; exact ⟨z, h, rfl⟩


-- created on 2026-10-23
-- updated on 2026-12-31
