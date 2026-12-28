module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ManifoldDFS
public import Def.v1.Atlas.GeometryOfManifolds.code.ManifoldDFS.Part2
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.ComplexProjectiveSpace
public import Instance.DifferentialFormSpace.CPn_Ω.CPn_VF
public section


/--
[CPn_fubiniStudy_not_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ComplexProjectiveSpace.lean)
-/
@[path]
private lemma CPn_fubiniStudy_not_exact_eq
  {n : ℕ}
-- given
  (hn : 0 < n) :
-- imply
  ¬ DifferentialFormSpace.IsExact' (CPn_VF n) (CPn_fubiniStudy n) := by
-- proof
  apply CPn_fubiniStudy_not_exact n hn

/--
[CPn_fubiniStudy_nonzero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ComplexProjectiveSpace.lean)
-/
@[path]
private lemma CPn_fubiniStudy_nonzero_eq
  {n : ℕ}
-- given
  (hn : 0 < n) :
-- imply
  CPn_fubiniStudy n ≠ 0 := by
-- proof
  apply CPn_fubiniStudy_nonzero n hn


-- created on 2026-10-23
