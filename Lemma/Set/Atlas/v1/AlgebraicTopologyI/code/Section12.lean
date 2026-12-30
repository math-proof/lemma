module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section12.Part2
open CategoryTheory AlgebraicTopology Limits BarycentricSubdivision
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[barycenter_coord](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section12.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {i : Fin (n + 1)} :
-- imply
  (barycenter n).val i = 1 / (n + 1 : ℝ) :=
-- proof
  rfl


/--
[barycenter_coord](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section12.lean)
-/
public abbrev BarycentricSubdivision.barycenter_coord := @_root_.main


/--
[chainGroup_eq_coprod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section12.lean)
-/
@[path]
private lemma chainGroup_eq_coprod_eq_path
  {X : TopCat.{0}}
  {n : ℕ} :
-- imply
  (singularChainFunctorZ.obj X).X n = ∐ (fun (_ : SingType X n) => AddCommGrpCat.of ℤ) := by
-- proof
  apply BarycentricSubdivision.chainGroup_eq_coprod X n


-- created on 2026-10-23
-- updated on 2026-12-30