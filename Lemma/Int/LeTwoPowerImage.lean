module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Abbrev.AbelianGroup.Nat.Type
open AbelianGroup
public section


/--
[twoPowerImage_succ_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/TwoPowerRank.lean)
-/
@[path]
private lemma main
  [AddCommGroup A]
  {k : ℕ} :
-- imply
  twoPowerImage A (k + 1) ≤ twoPowerImage A k := by
-- proof
  rintro x ⟨a, rfl⟩
  refine ⟨2 • a, ?_⟩
  simp only [LinearMap.lsmul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  rw [smul_smul]
  norm_num [pow_succ, mul_comm]


-- created on 2026-10-20
-- updated on 2026-11-30
