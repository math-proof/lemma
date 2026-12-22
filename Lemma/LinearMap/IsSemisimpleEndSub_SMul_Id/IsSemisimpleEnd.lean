module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Algebra.Lie.Sl2


/--
[semisimple_sub_smul_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/SL2FiniteDimReps.lean)
-/
@[path]
private lemma main
  [Field K]
  [AddCommGroup V]
  [Module K V]
  {f : V →ₗ[K] V}
  {c : K}
-- given
  (h_f : Module.End.IsSemisimple f) :
-- imply
  Module.End.IsSemisimple (f - c • LinearMap.id) := by
-- proof
  have h_smul : c • (LinearMap.id : V →ₗ[K] V) = algebraMap K _ c := by
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h_smul]
  exact Module.End.isSemisimple_sub_algebraMap_iff.mpr h_f


-- created on 2026-10-23
-- updated on 2026-12-21
