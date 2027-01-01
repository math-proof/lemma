module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
import all Def.v1.Atlas.Buildings.code.AffineCoxeter.CanonicalMetric.Part2
public import Def.v1.Atlas.Buildings.code.AffineCoxeter.CanonicalMetric.Part2
public import Theorem.v1.Atlas.Buildings.code.AffineCoxeter.CoxeterSimilitude
open Set AffineCoxeter
open scoped InnerProductSpace


public section

namespace AffineCoxeter

/--
[cor_affine_coxeter_similitude](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/CoxeterSimilitude.lean)
-/
theorem cor_affine_coxeter_similitude
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']
  {A : AffineCoxeterComplex E}
  {A' : AffineCoxeterComplex E'}
  {φ : SimplicialComplexIso A.complex A'.complex}
  {f : E →ᵃ[ℝ] E'}
-- given
  (hf_compat : ∀ v, f (A.vertexMap v) = A'.vertexMap (φ.toMorphism.toFun v)) :
-- imply
  ∃ (μ : ℝ), μ > 0 ∧ (∀ x y : E, euclideanDist (E := E') (f x) (f y) = μ * euclideanDist x y) ∧ A'.chamberDiameter = μ * A.chamberDiameter := by
-- proof
  -- upstream gap: `simplicial_iso_is_similitude_with_diameter` is not formalized in
  -- Theorem.v1.Atlas.Buildings.code.AffineCoxeter.CoxeterSimilitude (currently an empty stub);
  -- proving that an affine map compatible with a simplicial complex iso is a similitude with the
  -- chamber-diameter ratio requires the full Coxeter chamber-scaling argument.
  sorry

end AffineCoxeter

namespace AffineCoxeter

/--
[cor_affine_coxeter_isometry_normalized](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/CoxeterSimilitude.lean)
-/
theorem cor_affine_coxeter_isometry_normalized
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']
  {A : AffineCoxeterComplex E}
  {A' : AffineCoxeterComplex E'}
  {φ : SimplicialComplexIso A.complex A'.complex}
  {f : E →ᵃ[ℝ] E'}
-- given
  (hf_compat : ∀ v, f (A.vertexMap v) = A'.vertexMap (φ.toMorphism.toFun v)) :
-- imply
  ∀ x y : E, normalizedDist A' (f x) (f y) = normalizedDist A x y := by
-- proof
  obtain ⟨μ, hμ_pos, hsim, hdiam⟩ :=
    cor_affine_coxeter_similitude (A := A) (A' := A') (φ := φ) (f := f) hf_compat
  intro x y
  simp only [normalizedDist]
  calc
    euclideanDist (E := E') (f x) (f y) / A'.chamberDiameter =
        (μ * euclideanDist x y) / (μ * A.chamberDiameter) := by rw [hsim x y, hdiam]
    _ = euclideanDist x y / A.chamberDiameter := by
      field_simp [hμ_pos.ne', A.chamberDiameter_pos.ne']
end AffineCoxeter



-- created on 2026-10-23
