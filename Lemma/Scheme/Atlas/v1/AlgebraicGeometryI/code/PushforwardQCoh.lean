module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.PushforwardQCoh
open AlgebraicGeometry CategoryTheory TopologicalSpace Lemma24
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[affineOpens_coversTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PushforwardQCoh.lean)
-/
@[path]
private lemma main
  {Y : Scheme.{u}} :
-- imply
  (Opens.grothendieckTopology Y).CoversTop (fun (U : Y.affineOpens) => (U : TopologicalSpace.Opens Y)) := by
-- proof
  intro V x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨W, homOfLE hWV, ⟨⟨W, hW⟩, ⟨𝟙 _⟩⟩, hxW⟩


-- created on 2026-10-23
-- updated on 2026-12-30