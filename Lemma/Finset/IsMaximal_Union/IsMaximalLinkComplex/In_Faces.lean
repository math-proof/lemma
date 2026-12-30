module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.Building.LinkBuildingIsoHelper
open SimplicialComplex in
public section


/--
[union_maximal_of_linkComplex_maximal_helper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/LinkBuildingIsoHelper.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : SimplicialComplex V}
  {σ : Finset V}
  {τ : Finset V}
-- given
  (h_σ : σ ∈ K.faces)
  (h_τ_max : (K.linkComplex σ h_σ).IsMaximal τ) :
-- imply
  K.IsMaximal (σ ∪ τ) := by
-- proof
  apply union_maximal_of_linkComplex_maximal_helper h_σ h_τ_max


-- created on 2026-10-24
