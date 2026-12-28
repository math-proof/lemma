module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.LieGroups.code.CompositionSeries
open TriangularDecomposition


/--
[stdFiltMult_eq_dimHom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CompositionSeries.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [LieRing 𝔤]
  [LieAlgebra R 𝔤]
  {Δ : TriangularDecomposition R 𝔤}
  {r : PositiveRootData Δ}
  {w : WeylGroupData Δ}
  {ν μ : Δ.𝔥 →ₗ[R] R} :
-- imply
  standardFiltrationMultiplicity r w ν μ = dimHomProjectiveContragredientVerma R 𝔤 Δ r w ν μ := by
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-28
