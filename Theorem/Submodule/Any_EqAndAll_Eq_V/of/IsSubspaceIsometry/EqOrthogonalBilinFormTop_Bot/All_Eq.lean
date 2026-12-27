module
public import Lemma.Submodule.Any_EqAndAll_Eq_V.of.IsSubspaceIsometry.EqOrthogonalBilinFormTop_Bot.All_Eq
public section
open Submodule


/--
[isometry_extension_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/IsometryExtensionLemma.lean)
-/
theorem isometry_extension_lemma
  [Field k]
  [NeZero (2 : k)]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
  {U W : Submodule k V}
  {φ : U ≃ₗ[k] W}
-- given
  (h₀ : ∀ x y : V, B x y = B y x)
  (h₁ : LinearMap.BilinForm.orthogonal B ⊤ = ⊥)
  (h₂ : Garrett.IsSubspaceIsometry B U W φ) :
-- imply
  ∃ Φ : V ≃ₗ[k] V, (∀ v₁ v₂, B (Φ v₁) (Φ v₂) = B v₁ v₂) ∧ (∀ u : U, Φ (u : V) = (φ u : V)) :=
-- proof
  Any_EqAndAll_Eq_V.of.IsSubspaceIsometry.EqOrthogonalBilinFormTop_Bot.All_Eq.isometry_extension_lemma h₀ h₁ h₂

/--
[witt_cancellation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/IsometryExtensionLemma.lean)
-/
theorem witt_cancellation
  [Field k]
  [NeZero (2 : k)]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
  {U₁ U₂ : Submodule k V}
  {φ : U₁ ≃ₗ[k] U₂}
-- given
  (h₀ : ∀ x y : V, B x y = B y x)
  (h₁ : LinearMap.BilinForm.orthogonal B ⊤ = ⊥)
  (h₂ : Garrett.IsSubspaceIsometry B U₁ U₂ φ) :
-- imply
  ∃ ψ : (LinearMap.BilinForm.orthogonal B U₁) ≃ₗ[k] (LinearMap.BilinForm.orthogonal B U₂), Garrett.IsSubspaceIsometry B (LinearMap.BilinForm.orthogonal B U₁) (LinearMap.BilinForm.orthogonal B U₂) ψ :=
-- proof
  Any_EqAndAll_Eq_V.of.IsSubspaceIsometry.EqOrthogonalBilinFormTop_Bot.All_Eq.witt_cancellation h₀ h₁ h₂

/--
[witt_theorem_section_7_3](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/IsometryExtensionLemma.lean)
-/
theorem witt_theorem_section_7_3
  [Field k]
  [NeZero (2 : k)]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
-- given
  (h₀ : ∀ x y : V, B x y = B y x)
  (h₁ : LinearMap.BilinForm.orthogonal B ⊤ = ⊥) :
-- imply
  (∀ (U W : Submodule k V) (φ : U ≃ₗ[k] W), Garrett.IsSubspaceIsometry B U W φ → ∃ Φ : V ≃ₗ[k] V, (∀ v₁ v₂, B (Φ v₁) (Φ v₂) = B v₁ v₂) ∧ (∀ u : U, Φ (u : V) = (φ u : V))) ∧ (∀ (U₁ U₂ : Submodule k V) (φ : U₁ ≃ₗ[k] U₂), Garrett.IsSubspaceIsometry B U₁ U₂ φ → ∃ ψ : (LinearMap.BilinForm.orthogonal B U₁) ≃ₗ[k] (LinearMap.BilinForm.orthogonal B U₂), Garrett.IsSubspaceIsometry B (LinearMap.BilinForm.orthogonal B U₁) (LinearMap.BilinForm.orthogonal B U₂) ψ) :=
-- proof
  Any_EqAndAll_Eq_V.of.IsSubspaceIsometry.EqOrthogonalBilinFormTop_Bot.All_Eq.witt_theorem_section_7_3 h₀ h₁


-- created on 2026-10-23
