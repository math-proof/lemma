import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.Buildings.code.GeometricAlgebra.HyperbolicCancellation
import Lemma.Int.OrthogonalSum.eq.Add
open FiniteDimensional Module Garrett


/--
[nondeg_fst_of_orthogonalSum_nondeg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/LagrangianDimBound.lean)
-/
@[path]
private lemma nondeg_fst_of_orthogonalSum_nondeg
  [Field k]
  [AddCommGroup V₁]
  [Module k V₁]
  [AddCommGroup V₂]
  [Module k V₂]
  {B₁ : LinearMap.BilinForm k V₁}
  {B₂ : LinearMap.BilinForm k V₂}
-- given
  (h : BilinForm.IsNondegenerate' (BilinForm.orthogonalSum B₁ B₂)) :
-- imply
  BilinForm.IsNondegenerate' B₁ := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-10-26
