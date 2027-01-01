import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.EllipticCurves.code.HilbertClassPolynomial.Part2
open Polynomial Classical


/--
[CMjInvariants_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma main
  {D : ℤ}
-- given
  (h_D : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (CMjInvariants D h_D).Nonempty := by
-- proof
  -- `CMjInvariants` is `Finset.univ.image …` over the `Finite` instance that
  -- `Def/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean` leaves as a sorry,
  -- and no proper `imaginaryQuadraticOrder D h_D`-ideal is constructed anywhere in the
  -- repository, so no element of the class group (hence no `Nonempty` witness) exists.
  revert h_D
  sorry

/--
[hilbertClassPoly_natDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma hilbertClassPoly_natDegree
  {D : ℤ}
-- given
  (h_D : IsImaginaryQuadraticDiscriminant D) :
-- imply
  (hilbertClassPoly D h_D).natDegree = (CMjInvariants D h_D).card := by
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
  (h_int : ∀ j ∈ s, IsIntegral ℤ j) :
-- imply
  IsIntegral ℤ ((s.prod (fun j => X - C j)).coeff n) := by
-- proof
  have h_eq : s.prod (fun j => X - C j) = s.prod (fun j => X + C (-j)) := by
    congr 1
    ext j
    simp [sub_eq_add_neg, map_neg]
  rw [h_eq]
  if h_n : n ≤ s.card then
    rw [s.prod_X_add_C_coeff (fun j => -j) h_n]
    apply IsIntegral.sum
    intro t h_t
    apply IsIntegral.prod
    intro i h_i
    exact (h_int i ((Finset.mem_powersetCard.mp h_t).1 h_i)).neg
  else
    push Not at h_n
    have h_deg : (s.prod (fun j => X + C (-j))).natDegree = s.card := by
      conv_lhs => rw [h_eq.symm]
      rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C j)]
      simp
    have h_zero : (s.prod (fun j => X + C (-j))).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_iz : IsIntegral ℤ (0 : ℂ) := isIntegral_zero
    rwa [h_zero]
private lemma hilbertClassPoly_eval_eq_zero
  {D : ℤ}
  {j : ℂ}
-- given
  (h_D : IsImaginaryQuadraticDiscriminant D)
  (h_j : j ∈ CMjInvariants D h_D) :
-- imply
  Polynomial.eval j (hilbertClassPoly D h_D) = 0 := by
-- proof
  rw [hilbertClassPoly]
  simp only [eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨j, h_j, by simp⟩

/--
[hilbertClassPoly_isRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/HilbertClassPolynomial.lean)
-/
@[path]
private lemma hilbertClassPoly_isRoot
  {D : ℤ}
  {j : ℂ}
-- given
  (h_D : IsImaginaryQuadraticDiscriminant D)
  (h_j : j ∈ CMjInvariants D h_D) :
-- imply
  (hilbertClassPoly D h_D).IsRoot j :=
-- proof
  hilbertClassPoly_eval_eq_zero h_D h_j


-- created on 2026-10-23
-- updated on 2027-01-01
