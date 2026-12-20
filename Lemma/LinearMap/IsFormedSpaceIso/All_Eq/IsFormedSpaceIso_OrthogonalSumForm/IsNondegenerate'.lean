module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.GeometricAlgebra.WittCancellationDirectSum.Part3
open Garrett


/--
[extractEquiv_isometry](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/WittCancellationDirectSum.lean)
-/
@[path]
private lemma main
  [Field k]
  [NeZero (2 : k)]
  [AddCommGroup U]
  [Module k U]
  [FiniteDimensional k U]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  [AddCommGroup W]
  [Module k W]
  [FiniteDimensional k W]
  {B_U : LinearMap.BilinForm k U}
  {B_V : LinearMap.BilinForm k V}
  {B_W : LinearMap.BilinForm k W}
  {Ψ : (U × V) ≃ₗ[k] (U × W)}
-- given
  (h₀ : IsNondegenerate' B_U)
  (h₁ : IsFormedSpaceIso (orthogonalSumForm B_U B_V) (orthogonalSumForm B_U B_W) Ψ)
  (h₂ : ∀ u : U, Ψ (u, 0) = (u, 0)) :
-- imply
  IsFormedSpaceIso B_V B_W (extractEquiv B_U B_V B_W h₀ Ψ h₁ h₂) := by
-- proof
  intro v₁ v₂
  show B_W (Ψ (0, v₁)).2 (Ψ (0, v₂)).2 = B_V v₁ v₂
  have hfst := first_component_zero B_U B_V B_W h₀ Ψ h₁ h₂
  have key := h₁ (0, v₁) (0, v₂)
  simp [orthogonalSumForm_apply] at key
  rw [hfst v₁, hfst v₂] at key
  simp at key
  exact key


-- created on 2026-10-23
-- updated on 2026-12-20
