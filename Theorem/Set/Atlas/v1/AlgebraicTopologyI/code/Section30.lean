module
import all Def.v1.Atlas.AlgebraicTopologyI.code.Section30
import all Def.v1.Atlas.AlgebraicTopologyI.code.Section30.Part3

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section30.Part4

public section

open Matrix SymmetricBilinearForms SurfacesAndBilinearForms BilinearForm
open CategoryTheory AlgebraicTopology LinearMap SingularCohomology
open CategoryTheory AlgebraicTopology SingularCohomology
open LinearMap.BilinForm


namespace SymmetricBilinearForms

/--
[hyperbolicPlusIdentity_matrixCongruent_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma hyperbolicPlusIdentity_matrixCongruent_one :
-- imply
  MatrixCongruent hyperbolicPlusIdentity (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
-- proof
  refine ⟨!![1, 1, 1; 1, 0, 1; 0, 1, 1], ?_, ?_⟩
  ·
    decide
  ·
    decide
end SymmetricBilinearForms


namespace SurfacesAndBilinearForms

/--
[connectedSum_mv_restrictionMap₀_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma connectedSum_mv_restrictionMap₀_surjective (S₁ S₂ : CompactSurface) :
  Function.Surjective (connectedSum_mv_restrictionMap₀ S₁ S₂) := by
  intro x
  exact ⟨(x, 0), by simp [connectedSum_mv_restrictionMap₀]⟩

end SurfacesAndBilinearForms

namespace BilinearForm

/--
[restrict_nondegenerate_iff_disjoint_orthogonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma restrict_nondegenerate_iff_disjoint_orthogonal
  [Field K]
  [AddCommGroup V]
  [Module K V]
  [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}
  {W : Submodule K V}
-- given
  (hB_refl : B.IsRefl) :
-- imply
  (B.restrict W).Nondegenerate ↔ Disjoint W (B.orthogonal W) := by
-- proof
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hB_refl,
    isCompl_orthogonal_iff_disjoint hB_refl]

end BilinearForm

namespace BilinearForm

/--
[restrict_orthogonal_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma restrict_orthogonal_nondegenerate
  [Field K]
  [AddCommGroup V]
  [Module K V]
  [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}
  {W : Submodule K V}
-- given
  (hB : B.Nondegenerate)
  (hB_refl : B.IsRefl)
  (hW : (B.restrict W).Nondegenerate) :
-- imply
  (B.restrict (B.orthogonal W)).Nondegenerate := by
-- proof
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hB_refl,
    orthogonal_orthogonal hB hB_refl W]
  exact (isCompl_orthogonal_of_restrict_nondegenerate hB_refl hW).symm

end BilinearForm

namespace BilinearForm

/--
[orthogonalProdEquiv_respects_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma orthogonalProdEquiv_respects_form
  [Field K]
  [AddCommGroup V]
  [Module K V]
  [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}
  {W : Submodule K V}
  {x y : ↥W × ↥(B.orthogonal W)}
-- given
  (hB_refl : B.IsRefl)
  (hW : (B.restrict W).Nondegenerate) :
-- imply
  B (orthogonalProdEquiv B hB_refl hW x) (orthogonalProdEquiv B hB_refl hW y) = B (↑x.1) (↑y.1) + B (↑x.2) (↑y.2) := by
-- proof
  simp only [orthogonalProdEquiv, Submodule.coe_prodEquivOfIsCompl',
    map_add, LinearMap.add_apply]
  have h1 : B (↑x.1) (↑y.2) = 0 := (y.2).2 x.1 (x.1).2
  have h2 : B (↑x.2) (↑y.1) = 0 := hB_refl _ _ ((x.2).2 y.1 (y.1).2)
  simp [h1, h2]

end BilinearForm

namespace BilinearForm

/--
[restrict_nondegenerate_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section30.lean)
-/
lemma restrict_nondegenerate_characterization
  [Field K]
  [AddCommGroup V]
  [Module K V]
  [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}
  {W : Submodule K V}
-- given
  (hB : B.Nondegenerate)
  (hB_refl : B.IsRefl) :
-- imply
  ((B.restrict W).Nondegenerate ↔ Disjoint W (B.orthogonal W)) ∧ ((B.restrict W).Nondegenerate → (B.restrict (B.orthogonal W)).Nondegenerate) ∧ ((B.restrict W).Nondegenerate → ∃ (e : (↥W × ↥(B.orthogonal W)) ≃ₗ[K] V), ∀ (x y : ↥W × ↥(B.orthogonal W)), B (e x) (e y) = B (↑x.1) (↑y.1) + B (↑x.2) (↑y.2)) :=
-- proof
  ⟨restrict_nondegenerate_iff_disjoint_orthogonal hB_refl,
    fun hW => restrict_orthogonal_nondegenerate hB hB_refl hW,
    fun hW => ⟨orthogonalProdEquiv B hB_refl hW,
      fun x y => orthogonalProdEquiv_respects_form (x := x) (y := y) hB_refl hW⟩⟩
end BilinearForm
