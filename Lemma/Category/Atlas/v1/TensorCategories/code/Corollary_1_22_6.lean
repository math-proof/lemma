import Mathlib
import Initialize.Tactic.Attr.Basic
import Instance.v1.Atlas.TensorCategories.code.Corollary_1_22_6
open CategoryTheory Coalgebra HopfAlgebra LinearMap
open scoped TensorProduct


/--
[corollary_1_22_6_right_dual_action_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_22_6.lean)
-/
@[path]
private lemma main
  {k : Type u} [CommSemiring k]
  {H V : Type v} [Semiring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Module H V] [SMulCommClass k H V]
  {f : Module.Dual k V} :
-- imply
  corollary_1_22_6_right_dual_action (k := k) (H := H) 1 f = f := by
-- proof
  ext v
  simp [corollary_1_22_6_right_dual_action, corollary_1_22_6_smul_map]

/--
[corollary_1_22_6_right_dual_action_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_22_6.lean)
-/
@[path]
private lemma corollary_1_22_6_right_dual_action_mul
  {k : Type u} [CommSemiring k]
  {H V : Type v} [Semiring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Module H V] [SMulCommClass k H V]
  {a b : H}
  {f : Module.Dual k V} :
-- imply
  corollary_1_22_6_right_dual_action (k := k) (a * b) f = corollary_1_22_6_right_dual_action (k := k) a (corollary_1_22_6_right_dual_action (k := k) b f) := by
-- proof
  ext v
  simp only [corollary_1_22_6_right_dual_action, corollary_1_22_6_smul_map,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, antipode_mul_antidistrib, mul_smul]


-- created on 2026-10-23
-- updated on 2027-01-01
