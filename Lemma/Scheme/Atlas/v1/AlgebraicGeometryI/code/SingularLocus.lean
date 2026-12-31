import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.AlgebraicGeometryI.code.SingularLocus
open AlgebraicGeometry Algebra


/--
[singularLocus_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SingularLocus.lean)
-/
@[path]
private lemma singularLocus_isClosed
  {X : Scheme.{u}}
  {K : Type u}
  [Field K]
  {f : X ⟶ Spec (.of K)}
  [LocallyOfFinitePresentation f] :
-- imply
  IsClosed (singularLocus f) :=
-- proof
  f.isOpen_smoothLocus.isClosed_compl

/--
[singularLocus_ne_univ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SingularLocus.lean)
-/
@[path]
private lemma singularLocus_ne_univ
  {X : Scheme.{u}}
  {K : Type u}
  [Field K]
  [PerfectField K]
  [IsReduced X]
  [Nonempty X]
  {f : X ⟶ Spec (.of K)}
  [LocallyOfFinitePresentation f] :
-- imply
  singularLocus f ≠ Set.univ := by
-- proof
  sorry
private lemma singularLocusAlg_isClosed
  {X : Scheme.{u}}
  {K : Type u}
  [Field K]
  [CommRing A]
  [Algebra K A]
  [FinitePresentation K A] :
-- imply
  IsClosed (singularLocusAlg K A) :=
-- proof
  isOpen_smoothLocus.isClosed_compl


-- created on 2026-10-23
-- updated on 2026-12-31
