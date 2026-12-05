module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open AlgebraicGeometry CategoryTheory


/--
[localization_preserves_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohLocalization.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  {S : Submonoid R}
  {f : M →ₗ[R] N}
-- given
  (hf : Function.Injective f) :
-- imply
  Function.Injective (LocalizedModule.map S f) :=
-- proof
  LocalizedModule.map_injective S f hf

/--
[localization_preserves_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohLocalization.lean)
-/
@[path]
private lemma preserves_surjective_aux
  [CommRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  {S : Submonoid R}
  {f : M →ₗ[R] N}
-- given
  (hf : Function.Surjective f) :
-- imply
  Function.Surjective (LocalizedModule.map S f) :=
-- proof
  LocalizedModule.map_surjective S f hf

/--
[localization_exact_middle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohLocalization.lean)
-/
@[path]
private lemma exact_middle_aux
  [CommRing R]
  [AddCommGroup M'] [Module R M']
  [AddCommGroup M] [Module R M]
  [AddCommGroup M''] [Module R M'']
  {S : Submonoid R}
  {f : M' →ₗ[R] M}
  {g : M →ₗ[R] M''}
-- given
  (hex : Function.Exact f g) :
-- imply
  Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
-- proof
  LocalizedModule.map_exact S f g hex

/--
[localization_preserves_exactness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohLocalization.lean)
-/
@[path]
private lemma preserves_exactness_aux
  [CommRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
  {S : Submonoid R}
  {f : M →ₗ[R] N}
  {g : N →ₗ[R] P}
-- given
  (hfg : Function.Exact f g) :
-- imply
  Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
-- proof
  LocalizedModule.map_exact S f g hfg


-- created on 2026-10-23
-- updated on 2026-12-05
