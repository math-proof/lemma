module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part5
open CategoryTheory MonoidalCategory TensorCategories


/--
[QuasiTensorFunctor.isLeftExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma main
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {Q : QuasiTensorFunctor k C D} :
-- imply
  Q.F.PreservesMonomorphisms :=
-- proof
  Q.preservesMono

public abbrev TensorCategories.QuasiTensorFunctor.isLeftExact := @QuasiTensorFunctor.preservesMono

/--
[QuasiTensorFunctor.isRightExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma quasiTensorFunctor_isRightExact
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {Q : QuasiTensorFunctor k C D} :
-- imply
  Q.F.PreservesEpimorphisms :=
-- proof
  Q.preservesEpi

public abbrev TensorCategories.QuasiTensorFunctor.isRightExact := @QuasiTensorFunctor.preservesEpi

/--
[QuasiTensorFunctor.isFaithful](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma quasiTensorFunctor_isFaithful
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {Q : QuasiTensorFunctor k C D} :
-- imply
  Q.F.Faithful :=
-- proof
  Q.faithful

public abbrev TensorCategories.QuasiTensorFunctor.isFaithful := @QuasiTensorFunctor.faithful

/--
[TensorFunctor.isLeftExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma tensorFunctor_isLeftExact
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {T : TensorFunctor k C D} :
-- imply
  T.F.PreservesMonomorphisms :=
-- proof
  T.preservesMono

public abbrev TensorCategories.TensorFunctor.isLeftExact := @TensorFunctor.preservesMono

/--
[TensorFunctor.isRightExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma tensorFunctor_isRightExact
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {T : TensorFunctor k C D} :
-- imply
  T.F.PreservesEpimorphisms :=
-- proof
  T.preservesEpi

public abbrev TensorCategories.TensorFunctor.isRightExact := @TensorFunctor.preservesEpi

/--
[TensorFunctor.isFaithful](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctor.lean)
-/
@[path]
private lemma tensorFunctor_isFaithful
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Abelian D]
  {T : TensorFunctor k C D} :
-- imply
  T.F.Faithful :=
-- proof
  T.faithful

public abbrev TensorCategories.TensorFunctor.isFaithful := @TensorFunctor.faithful


-- created on 2026-10-23
-- updated on 2026-12-13
