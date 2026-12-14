module
public import Initialize.Tactic.Attr.Basic
public import Instance.LinearAlgebra.BilinearForm.TorsionFreeFractionRing
public import Theorem.RingTheory.FractionalIdeal.Dual.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped nonZeroDivisors
open Module


/--
[dualSubmodule_mul_eq_div](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K} :
-- imply
  LinearMap.BilinForm.dualSubmodule (LinearMap.mul K K : LinearMap.BilinForm K K) M =
    (1 : Submodule A K) / M := by
-- proof
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_div_iff_forall_mul_mem,
    LinearMap.mul_apply']

public abbrev dualSubmodule_mul_eq_div := @main

/--
[Submodule.dualEquivMulDualSubmodule_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma dualEquivMulDualSubmodule_spec
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K}
  {f : Module.Dual A M}
  {m : M}
-- given
  (h : M ≠ ⊥) :
-- imply
  algebraMap A K (f m) = (M.dualEquivMulDualSubmodule h f : K) * (m : K) := by
-- proof
  have hfun : LinearMap.BilinForm.dualSubmoduleToDual
    (LinearMap.mul K K : LinearMap.BilinForm K K) M
    (M.dualEquivMulDualSubmodule h f) = f :=
    LinearEquiv.symm_apply_apply (M.dualEquivMulDualSubmodule h) f
  have hcon := congrArg (fun g : Module.Dual A M => g m) hfun
  have hmap := congrArg (algebraMap A K) hcon
  rw [← hmap, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
    LinearMap.BilinForm.dualSubmodulePairing_spec, LinearMap.mul_apply']

public abbrev Submodule.dualEquivMulDualSubmodule_spec
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K}
  {f : Module.Dual A M}
  {m : M}
  (h : M ≠ ⊥) :
  algebraMap A K (f m) = (M.dualEquivMulDualSubmodule h f : K) * (m : K) :=
  _root_.dualEquivMulDualSubmodule_spec h

/--
[Submodule.exists_mul_rep](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma exists_mul_rep_eq
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K}
  {f : Module.Dual A M}
-- given
  (h : M ≠ ⊥) :
-- imply
  ∃ x : K, ∀ m : M, algebraMap A K (f m) = x * m := by
-- proof
  apply M.exists_mul_rep h f

public abbrev Submodule_exists_mul_rep_eq :=
  @exists_mul_rep_eq

/--
[LinearMap.BilinForm.mul_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma mul_nondegenerate_eq
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] :
-- imply
  (LinearMap.mul K K : LinearMap.BilinForm K K).Nondegenerate := by
-- proof
  apply LinearMap.BilinForm.mul_nondegenerate

public abbrev LinearMap_BilinForm_mul_nondegenerate_eq :=
  @mul_nondegenerate_eq

/--
[Submodule.span_coe_eq_top](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma span_coe_eq_top_eq
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K}
-- given
  (h : M ≠ ⊥) :
-- imply
  Submodule.span K (M : Set K) = ⊤ := by
-- proof
  apply M.span_coe_eq_top h

public abbrev Submodule_span_coe_eq_top_eq :=
  @span_coe_eq_top_eq

/--
[Submodule.mul_dualSubmoduleToDual_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma mul_dualSubmoduleToDual_surjective_eq
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {M : Submodule A K}
-- given
  (h : M ≠ ⊥) :
-- imply
  Function.Surjective (LinearMap.BilinForm.dualSubmoduleToDual
    (LinearMap.mul K K : LinearMap.BilinForm K K) M) := by
-- proof
  apply M.mul_dualSubmoduleToDual_surjective h

public abbrev Submodule_mul_dualSubmoduleToDual_surjective_eq :=
  @mul_dualSubmoduleToDual_surjective_eq

/--
[FractionalIdeal.coe_inv_eq_mul_dualSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean)
-/
@[path]
private lemma coe_inv_eq_mul_dualSubmodule_eq
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K}
-- given
  (h : I ≠ 0) :
-- imply
  ((I⁻¹ : FractionalIdeal A⁰ K) : Submodule A K) =
    LinearMap.BilinForm.dualSubmodule
    (LinearMap.mul K K : LinearMap.BilinForm K K)
    (I : Submodule A K) := by
-- proof
  apply I.coe_inv_eq_mul_dualSubmodule h

public abbrev FractionalIdeal_coe_inv_eq_mul_dualSubmodule_eq :=
  @coe_inv_eq_mul_dualSubmodule_eq


-- created on 2026-10-20
-- updated on 2026-12-14
