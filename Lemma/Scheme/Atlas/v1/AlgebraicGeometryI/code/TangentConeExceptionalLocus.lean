module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.TangentConeExceptionalLocus.Part2
open Polynomial TangentCone


/--
[monomial_mem_reesAlgebra](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TangentConeExceptionalLocus.lean)
-/
@[path]
private lemma monomial_mem_reesAlgebra_aux
  [CommRing R]
  {I : Ideal R}
  {n : ℕ}
  {a : R}
-- given
  (ha : a ∈ I ^ n) :
-- imply
  Polynomial.monomial n a ∈ reesAlgebra I := by
-- proof
  intro i
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  ·
    subst h
    exact ha
  · exact (I ^ i).zero_mem

/--
[reesToAssocGraded_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TangentConeExceptionalLocus.lean)
-/
@[path]
private lemma reesToAssocGraded_surjective_aux
  [CommRing R]
  {I : Ideal R}
  {n : ℕ} :
-- imply
  Function.Surjective (reesToAssocGradedComponent R I n) := by
-- proof
  intro x
  obtain ⟨⟨a, ha⟩, hx⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨⟨Polynomial.monomial n a,
    monomial_mem_reesAlgebra_aux (R := R) (I := I) (n := n) (a := a) ha⟩, ?_⟩
  simp only [reesToAssocGradedComponent, assocGradedProj, Polynomial.coeff_monomial]
  exact hx

/--
[reesToAssocGraded_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TangentConeExceptionalLocus.lean)
-/
@[path]
private lemma reesToAssocGraded_eq_zero_iff_aux
  [CommRing R]
  {I : Ideal R}
  {n : ℕ}
  {f : reesAlgebra I} :
-- imply
  reesToAssocGradedComponent R I n f = 0 ↔ (f : Polynomial R).coeff n ∈ (I ^ (n + 1) : Ideal R) := by
-- proof
  unfold reesToAssocGradedComponent assocGradedProj
  constructor
  ·
    intro h
    exact (Submodule.Quotient.mk_eq_zero
      (Submodule.comap (I ^ n).subtype (I ^ (n + 1) : Submodule R R))).mp h
  · exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr h

/--
[mem_reesAugmentationIdeal_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TangentConeExceptionalLocus.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {I : Ideal R}
  {f : reesAlgebra I} :
-- imply
  f ∈ reesAugmentationIdeal R I ↔ ∀ n, reesToAssocGradedComponent R I n f = 0 := by
-- proof
  constructor
  ·
    intro hf n
    exact (reesToAssocGraded_eq_zero_iff_aux (R := R) (I := I) (n := n) (f := f)).mpr (hf n)
  ·
    intro hf n
    exact (reesToAssocGraded_eq_zero_iff_aux (R := R) (I := I) (n := n) (f := f)).mp (hf n)


-- created on 2026-10-23
-- updated on 2026-12-05
