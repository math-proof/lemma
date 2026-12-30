module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[tensor_rTensor_rightExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Lem2364.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [AddCommGroup M]
  [AddCommGroup N]
  [AddCommGroup P]
  [Module R M]
  [Module R N]
  [Module R P]
  {A : Type*}
  [AddCommGroup A]
  [Module R A]
  {f : M →ₗ[R] N}
  {g : N →ₗ[R] P}
-- given
  (hfg : Function.Exact f g)
  (hg : Function.Surjective g) :
-- imply
  Function.Exact (LinearMap.rTensor A f) (LinearMap.rTensor A g) ∧ Function.Surjective (LinearMap.rTensor A g) :=
-- proof
  ⟨rTensor_exact A hfg hg, LinearMap.rTensor_surjective A hg⟩


-- created on 2026-10-23
-- updated on 2026-12-30