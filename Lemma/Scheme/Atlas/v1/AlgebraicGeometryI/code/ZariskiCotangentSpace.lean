module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dual.Defs
public import Instance.v1.Atlas.AlgebraicGeometryI.code.ZariskiCotangentSpace
public import Instance.Module.ResidueField.ZariskiTangentSpace
public import Abbrev.Type.Type
open IsLocalRing
public section


/--
[ZariskiCotangentSpace.eq_maximalIdeal_cotangent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiCotangentSpace.lean)
-/
@[path]
private lemma main
  {R : Type u} [CommRing R] [IsLocalRing R] :
-- imply
  ZariskiCotangentSpace R = (maximalIdeal R).Cotangent :=
-- proof
  rfl

/--
[ZariskiTangentSpace.eq_dual](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiCotangentSpace.lean)
-/
@[path]
private lemma eq_dual
  {R : Type u} [CommRing R] [IsLocalRing R] :
-- imply
  ZariskiTangentSpace R = Module.Dual (ResidueField R) (CotangentSpace R) :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-11-30
