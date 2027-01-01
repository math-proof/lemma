import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory AlgebraicGeometry

/--
[AlgebraicGeometry_IsAffineOpen_isRegularLocalRing_stalk_of_isRegularRing](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_IsAffineOpen_isRegularLocalRing_stalk_of_isRegularRing.lean)
-/
@[path]
private lemma main
  {X : Scheme.{u}}
  {U : X.Opens}
  {x : X}
-- given
  (h₀ : IsAffineOpen U)
  (h₁ : IsRegularRing Γ(X, U))
  (h₂ : x ∈ U) :
-- imply
  IsRegularLocalRing (X.presheaf.stalk x) := by
-- proof
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x h₂).hom.toAlgebra
  have := h₀.isLocalization_stalk ⟨x, h₂⟩
  have := h₁
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (h₀.primeIdealOf ⟨x, h₂⟩).asIdeal.primeCompl
      (Localization.AtPrime (h₀.primeIdealOf ⟨x, h₂⟩).asIdeal) (X.presheaf.stalk x)).toRingEquiv


-- created on 2026-10-05
-- updated on 2027-01-01
