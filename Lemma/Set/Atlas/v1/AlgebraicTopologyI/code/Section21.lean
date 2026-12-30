module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[tensor_right_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section21.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [AddCommGroup N']
  [AddCommGroup N]
  [AddCommGroup N'']
  [Module R N']
  [Module R N]
  [Module R N'']
  {M : Type*}
  [AddCommGroup M]
  [Module R M]
  {f : N' →ₗ[R] N}
  {g : N →ₗ[R] N''}
-- given
  (hfg : Function.Exact f g)
  (hg : Function.Surjective g) :
-- imply
  Function.Exact (LinearMap.lTensor M f) (LinearMap.lTensor M g) ∧ Function.Surjective (LinearMap.lTensor M g) :=
-- proof
  ⟨lTensor_exact M hfg hg, LinearMap.lTensor_surjective M hg⟩


/--
[tensor_right_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section21.lean)
-/
public abbrev TensorProductsAndTor.tensor_right_exact := @_root_.main



/--
[directSum_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section21.lean)
-/
@[path]
private lemma directSum_exact_path
  [Semiring R]
  {M' : ι → Type*}
  [∀ i, AddCommMonoid (M' i)]
  [∀ i, Module R (M' i)]
  {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
  {M'' : ι → Type*}
  [∀ i, AddCommMonoid (M'' i)]
  [∀ i, Module R (M'' i)]
-- given
  (f : ∀ i, M' i →ₗ[R] M i)
  (g : ∀ i, M i →ₗ[R] M'' i)
  (hexact : ∀ i, Function.Exact (f i) (g i)) :
-- imply
  Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
-- proof
  rw [LinearMap.exact_iff, DirectSum.ker_lmap, DirectSum.range_lmap]
  congr 1
  simp_rw [fun i => LinearMap.exact_iff.mp (hexact i)]


-- created on 2026-10-23
-- updated on 2026-12-30