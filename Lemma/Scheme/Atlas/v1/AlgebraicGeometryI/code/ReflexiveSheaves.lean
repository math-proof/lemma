module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Ideal.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ReflexiveSheaves.Part2
public import Instance.IsReflexive.Type.FunctionFin1
open ReflexiveSheaf Module
public section


/--
[isReflexive_iff_eval_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ReflexiveSheaves.lean)
-/
@[path]
private lemma main
  [CommSemiring R] [AddCommMonoid M] [Module R M] :
-- imply
  IsReflexive R M ↔ Function.Bijective (Dual.eval R M) :=
-- proof
  ⟨fun h => h.bijective_dual_eval', fun h => ⟨h⟩⟩

/--
[eval_apply_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ReflexiveSheaves.lean)
-/
@[path]
private lemma eval_apply_eq_aux
  [CommSemiring R] [AddCommMonoid M] [Module R M]
  {m : M} {φ : Dual R M} :
-- imply
  doubleDualMap R M m φ = φ m :=
-- proof
  rfl

/--
[locallyFree_isReflexive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ReflexiveSheaves.lean)
-/
@[path]
private lemma locallyFree_isReflexive_aux
  [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
-- imply
  IsReflexive R M :=
-- proof
  Module.instIsReflexiveOfFiniteOfProjective R M


lemma ReflexiveSheaf.isReflexive_iff_eval_bijective
  [CommSemiring R] [AddCommMonoid M] [Module R M] :
-- imply
  IsReflexive R M ↔ Function.Bijective (Dual.eval R M) :=
-- proof
  main


lemma ReflexiveSheaf.eval_apply_eq
  [CommSemiring R] [AddCommMonoid M] [Module R M]
  {m : M} {φ : Dual R M} :
-- imply
  doubleDualMap R M m φ = φ m :=
-- proof
  eval_apply_eq_aux


lemma ReflexiveSheaf.locallyFree_isReflexive
  [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
-- imply
  IsReflexive R M :=
-- proof
  locallyFree_isReflexive_aux


-- created on 2026-10-23
