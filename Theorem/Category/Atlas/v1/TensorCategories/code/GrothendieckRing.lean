module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2

public section

open Finset FusionRing FusionRing.GrRingOf repZ2
open FusionRing



/--
[basisVec_unit_eq_grOne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem basisVec_unit_eq_grOne
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι} :
  basisVec R.unit = R.grOne := by
  funext k; simp [basisVec, grOne]

/--
[grothendieckRing_mul_assoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem grothendieckRing_mul_assoc
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRingOf R} :
  a * b * c = a * (b * c) :=
  mul_assoc a b c

/--
[Lemma_1_16_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem Lemma_1_16_1
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRingOf R} :
  a * b * c = a * (b * c) :=
  mul_assoc a b c

/--
[FusionRingHom.grMap_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem fusionRingHom_grMap_one
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S} :
  φ.grMap R.grOne = S.grOne := by
  funext l; simp only [FusionRingHom.grMap, grOne]
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact φ.map_unit l

/--
[FusionRingHom.grMap_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem fusionRingHom_grMap_add
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S}
  {f g : GrRing ι} :
  φ.grMap (fun k => f k + g k) = fun l => φ.grMap f l + φ.grMap g l := by
  funext l; simp only [FusionRingHom.grMap]
  simp_rw [add_mul, Finset.sum_add_distrib]

/--
[FusionRingHom.grMap_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem fusionRingHom_grMap_mul
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S}
  {f g : GrRing ι} :
  φ.grMap (R.grMul f g) = S.grMul (φ.grMap f) (φ.grMap g) := by
  funext l; simp only [FusionRingHom.grMap, grMul]
  trans (∑ i : ι, ∑ j : ι, f i * g j *
    (Finset.univ.sum fun k => (R.N i j k : ℤ) * φ.M k l))
  ·
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  ·
    simp_rw [φ.map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    congr 1; ext p; congr 1; ext q; congr 1; ext i; congr 1; ext j; ring

/--
[mul_e1_e1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem repZ2_mul_e1_e1 :
  grMul (R := repZ2) (basisVec 1) (basisVec 1) = (basisVec 0 : GrRing (Fin 2)) := by
  funext k; simp only [grMul, basisVec]
  revert k; decide

/--
[coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem coeff_zero_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {k : ι} :
  (0 : GrRingOf R).coeff k = 0 := rfl

/--
[coeff_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem coeff_add_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b : GrRingOf R}
  {k : ι} :
  (a + b).coeff k = a.coeff k + b.coeff k := rfl

/--
[coeff_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem coeff_neg_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : GrRingOf R}
  {k : ι} :
  (-a).coeff k = -a.coeff k := rfl

/--
[coeff_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private theorem coeff_sub_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b : GrRingOf R}
  {k : ι} :
  (a - b).coeff k = a.coeff k - b.coeff k := rfl


-- created on 2026-10-23
end
