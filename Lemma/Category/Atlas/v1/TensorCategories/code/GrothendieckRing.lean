module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
open Finset FusionRing FusionRing.GrRingOf repZ2


/--
[unit_mul_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma main
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {j k : ι} :
-- imply
  (R.N R.unit j k : ℤ) = if j = k then 1 else 0 := by
-- proof
  rw [R.unit_mul]; split <;> simp

/--
[mul_unit_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma mul_unit_int
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {i k : ι} :
-- imply
  (R.N i R.unit k : ℤ) = if i = k then 1 else 0 := by
-- proof
  rw [R.mul_unit]; split <;> simp

/--
[assoc_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma assoc_int
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {i j k l : ι} :
-- imply
  (univ.sum fun m => (R.N i j m : ℤ) * (R.N m k l : ℤ)) = (univ.sum fun m => (R.N j k m : ℤ) * (R.N i m l : ℤ)) := by
-- proof
  exact_mod_cast R.assoc i j k l

/--
[sum_ite_const_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma sum_ite_const_zero
  [AddCommMonoid α]
  {p : Prop} [Decidable p]
  {s : Finset ι'}
  {f : ι' → α} :
-- imply
  (∑ x ∈ s, if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
-- proof
  split <;> simp_all

/--
[grMul_one_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_one_left
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {f : GrRing ι} :
-- imply
  R.grMul R.grOne f = f := by
-- proof
  funext k
  simp only [grMul, grOne]
  trans (∑ i : ι, (if i = R.unit then (1 : ℤ) else 0) * (∑ j : ι, f j * (R.N i j k : ℤ)))
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  trans (∑ i : ι, if i = R.unit then (∑ j : ι, f j * (R.N i j k : ℤ)) else 0)
  ·
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  trans (∑ j : ι, f j * (if j = k then (1 : ℤ) else 0))
  ·
    apply Finset.sum_congr rfl
    intro j _
    rw [main]
  trans (∑ j : ι, if j = k then f j else 0)
  ·
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  ·
    intro j _ hj
    rw [ite_eq_right hj]
  ·
    intro hk
    exact absurd (Finset.mem_univ k) hk

/--
[grMul_one_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_one_right
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {f : GrRing ι} :
-- imply
  R.grMul f R.grOne = f := by
-- proof
  funext k
  simp only [grMul, grOne]
  trans (∑ i : ι, ∑ j : ι, f i * ((if j = R.unit then (1 : ℤ) else 0) * (R.N i j k : ℤ)))
  ·
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  trans (∑ i : ι, f i * (∑ j : ι, (if j = R.unit then (1 : ℤ) else 0) * (R.N i j k : ℤ)))
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  trans (∑ i : ι, f i * (if i = k then (1 : ℤ) else 0))
  ·
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    trans (∑ j : ι, if j = R.unit then (R.N i j k : ℤ) else 0)
    ·
      apply Finset.sum_congr rfl
      intro j _
      split <;> ring
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), _root_.mul_unit_int]
  trans (∑ i : ι, if i = k then f i else 0)
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl]
  ·
    intro i _ hi
    rw [ite_eq_right hi]
  ·
    intro hk
    exact absurd (Finset.mem_univ k) hk

/--
[inner_sum_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma inner_sum_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRing ι}
  {l i j k : ι} :
-- imply
  (∑ m : ι, a i * (b j * (c k * ((R.N i j m : ℤ) * (R.N m k l : ℤ))))) = (∑ q : ι, a i * (b j * (c k * ((R.N j k q : ℤ) * (R.N i q l : ℤ))))) := by
-- proof
  simp_rw [← Finset.mul_sum]
  congr 3
  exact _root_.assoc_int (R := R) (i := i) (j := j) (k := k) (l := l)

/--
[grMul_assoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_assoc
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRing ι} :
-- imply
  R.grMul (R.grMul a b) c = R.grMul a (R.grMul b c) := by
-- proof
  funext l; simp only [grMul]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  trans (∑ i : ι, ∑ j, ∑ k, ∑ m,
    a i * (b j * (c k * ((R.N i j m : ℤ) * (R.N m k l : ℤ)))))
  ·
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k; congr 1; ext m; ring
  ·
    conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k
    exact _root_.inner_sum_eq (R := R) (a := a) (b := b) (c := c) (l := l) (i := i) (j := j) (k := k)

/--
[grMul_left_distrib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_left_distrib
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRing ι} :
-- imply
  R.grMul a (fun k => b k + c k) = fun k => R.grMul a b k + R.grMul a c k := by
-- proof
  funext l; simp only [grMul]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/--
[grMul_right_distrib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_right_distrib
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRing ι} :
-- imply
  R.grMul (fun k => a k + b k) c = fun k => R.grMul a c k + R.grMul b c k := by
-- proof
  funext l; simp only [grMul]
  simp_rw [add_mul, Finset.sum_add_distrib]

/--
[grMul_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grMul_zero
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : GrRing ι} :
-- imply
  R.grMul a (fun _ => 0) = fun _ => 0 := by
-- proof
  funext l; simp only [grMul]; simp

/--
[grZero_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grZero_mul
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : GrRing ι} :
-- imply
  R.grMul (fun _ => 0) a = fun _ => 0 := by
-- proof
  funext l; simp only [grMul]; simp

/--
[basisVec_unit_eq_grOne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma basisVec_unit_eq_grOne
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι} :
-- imply
  basisVec R.unit = R.grOne := by
-- proof
  funext k; simp [basisVec, grOne]

/--
[grothendieckRing_mul_assoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma grothendieckRing_mul_assoc
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRingOf R} :
-- imply
  a * b * c = a * (b * c) :=
-- proof
  mul_assoc a b c

/--
[Lemma_1_16_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma Lemma_1_16_1
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b c : GrRingOf R} :
-- imply
  a * b * c = a * (b * c) :=
-- proof
  mul_assoc a b c

/--
[FusionRingHom.grMap_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma fusionRingHom_grMap_one
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S} :
-- imply
  φ.grMap R.grOne = S.grOne := by
-- proof
  funext l; simp only [FusionRingHom.grMap, grOne]
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact φ.map_unit l

/--
[FusionRingHom.grMap_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma fusionRingHom_grMap_add
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S}
  {f g : GrRing ι} :
-- imply
  φ.grMap (fun k => f k + g k) = fun l => φ.grMap f l + φ.grMap g l := by
-- proof
  funext l; simp only [FusionRingHom.grMap]
  simp_rw [add_mul, Finset.sum_add_distrib]

/--
[FusionRingHom.grMap_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma fusionRingHom_grMap_mul
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S}
  {f g : GrRing ι} :
-- imply
  φ.grMap (R.grMul f g) = S.grMul (φ.grMap f) (φ.grMap g) := by
-- proof
  funext l; simp only [FusionRingHom.grMap, grMul]
  trans (∑ i : ι, ∑ j : ι, f i * g j * ∑ k : ι, (R.N i j k : ℤ) * φ.M k l)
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
private lemma repZ2_mul_e1_e1 :
-- imply
  grMul repZ2 (basisVec (1 : Fin 2)) (basisVec 1) = (basisVec 0 : GrRing (Fin 2)) := by
-- proof
  funext k; simp only [grMul, basisVec]
  revert k; decide

/--
[coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma coeff_zero_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {k : ι} :
-- imply
  (0 : GrRingOf R).coeff k = 0 :=
-- proof
  FusionRing.GrRingOf.coeff_zero (R := R) k

/--
[coeff_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma coeff_add_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b : GrRingOf R}
  {k : ι} :
-- imply
  (a + b).coeff k = a.coeff k + b.coeff k :=
-- proof
  FusionRing.GrRingOf.coeff_add (R := R) a b k

/--
[coeff_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma coeff_neg_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a : GrRingOf R}
  {k : ι} :
-- imply
  (-a).coeff k = -a.coeff k :=
-- proof
  FusionRing.GrRingOf.coeff_neg (R := R) a k

/--
[coeff_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean)
-/
@[path]
private lemma coeff_sub_eq
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {a b : GrRingOf R}
  {k : ι} :
-- imply
  (a - b).coeff k = a.coeff k - b.coeff k :=
-- proof
  FusionRing.GrRingOf.coeff_sub (R := R) a b k


-- created on 2026-10-23
-- updated on 2026-12-29
