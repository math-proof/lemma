module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec10CoherentSheaf
open AlgebraicGeometry CategoryTheory
public section


/--
[isCoherentModule_iff_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec10CoherentSheaf.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [AddCommGroup M] [Module R M] :
-- imply
  IsCoherentModule R M ↔ Module.Finite R M :=
-- proof
  Iff.rfl

/--
[fg_noetherian_finitePresentation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec10CoherentSheaf.lean)
-/
@[path]
private lemma fg_noetherian_finitePresentation_aux
  [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] :
-- imply
  Module.FinitePresentation R M :=
-- proof
  Module.finitePresentation_of_finite R M

/--
[isCoherentModule_iff_finitePresentation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec10CoherentSheaf.lean)
-/
@[path]
private lemma isCoherentModule_iff_finitePresentation_aux
  [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] :
-- imply
  IsCoherentModule R M ↔ Module.FinitePresentation R M :=
-- proof
  (Module.finitePresentation_iff_finite R M).symm


lemma isCoherentModule_iff_finite
  [CommRing R]
  [AddCommGroup M] [Module R M] :
-- imply
  IsCoherentModule R M ↔ Module.Finite R M :=
-- proof
  main


lemma fg_noetherian_finitePresentation
  [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] :
-- imply
  Module.FinitePresentation R M :=
-- proof
  fg_noetherian_finitePresentation_aux


lemma isCoherentModule_iff_finitePresentation
  [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] :
-- imply
  IsCoherentModule R M ↔ Module.FinitePresentation R M :=
-- proof
  isCoherentModule_iff_finitePresentation_aux


-- created on 2026-10-23
