module

public import Mathlib
public import Structure.v1.Atlas.AlgebraicGeometryI.code.SerreDualityStatement

public section

universe u
namespace SerreDualityStatement
variable {k : Type u} [Field k]

attribute [instance] SmoothCompleteCurveVS.globalSections_addCommGroup
attribute [instance] SmoothCompleteCurveVS.globalSections_module
attribute [instance] SmoothCompleteCurveVS.globalSections_finiteDimensional
attribute [instance] SmoothCompleteCurveVS.H1_addCommGroup
attribute [instance] SmoothCompleteCurveVS.H1_module
attribute [instance] SmoothCompleteCurveVS.H1_finiteDimensional

/-- Serre duality (Thm 24.3): for a locally free sheaf `E` on a complete smooth
irreducible curve, the canonical isomorphism `Γ(E)* ≅ H¹(E∨ ⊗ K_X)`. -/
noncomputable def serre_duality_iso (X : SmoothCompleteCurveVS k) (E : X.LocallyFreeSheaf) :
    Module.Dual k (X.globalSections E) ≃ₗ[k] X.H1 (X.serreDual E) := by sorry

/-- Serre duality at the dimension level: `dim Γ(E) = dim H¹(E∨ ⊗ K_X)`. -/
theorem serre_duality_finrank_general (X : SmoothCompleteCurveVS k) (E : X.LocallyFreeSheaf) :
    Module.finrank k (X.globalSections E) = Module.finrank k (X.H1 (X.serreDual E)) := by
  rw [← Subspace.dual_finrank_eq (K := k) (V := X.globalSections E)]
  exact LinearEquiv.finrank_eq (serre_duality_iso X E)

/-- Reverse direction of Serre duality: `dim H¹(E) = dim Γ(E∨ ⊗ K_X)`, obtained
by applying the forward statement to `E∨ ⊗ K_X` and using the involution. -/
theorem serre_duality_reverse_finrank_general (X : SmoothCompleteCurveVS k)
    (E : X.LocallyFreeSheaf) :
    Module.finrank k (X.H1 E) = Module.finrank k (X.globalSections (X.serreDual E)) := by
  have hfwd := serre_duality_finrank_general X (X.serreDual E)
  have hH1 : Module.finrank k (X.H1 (X.serreDual (X.serreDual E))) =
      Module.finrank k (X.H1 E) :=
    LinearEquiv.finrank_eq (X.serreDual_H1_equiv E)
  linarith

end SerreDualityStatement

open SerreDualityStatement


/--
[serre_duality_finrank_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityStatement.lean)
-/
public theorem serre_duality_finrank_general_eq
  {k : Type u}
  [Field k]
  {X : SmoothCompleteCurveVS k}
  {E : X.LocallyFreeSheaf} :
-- imply
  Module.finrank k (X.globalSections E) = Module.finrank k (X.H1 (X.serreDual E)) := by
-- proof
  apply SerreDualityStatement.serre_duality_finrank_general X E

/--
[serre_duality_reverse_finrank_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityStatement.lean)
-/
public theorem serre_duality_reverse_finrank_general_eq
  {k : Type u}
  [Field k]
  {X : SmoothCompleteCurveVS k}
  {E : X.LocallyFreeSheaf} :
-- imply
  Module.finrank k (X.H1 E) = Module.finrank k (X.globalSections (X.serreDual E)) := by
-- proof
  apply SerreDualityStatement.serre_duality_reverse_finrank_general X E


-- created on 2026-10-23
