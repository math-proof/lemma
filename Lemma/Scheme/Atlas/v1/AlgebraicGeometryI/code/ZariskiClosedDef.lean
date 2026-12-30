module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ZariskiClosedDef
open MvPolynomial
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_affineZeroLocus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiClosedDef.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  [CommRing k]
  {S : Set (MvPolynomial (Fin n) k)}
  {p : Fin n → k} :
-- imply
  p ∈ AffineZeroLocus k S ↔ ∀ f ∈ S, MvPolynomial.aeval p f = 0 :=
-- proof
  Iff.rfl


/--
[mem_affineZeroLocus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiClosedDef.lean)
-/
public abbrev mem_affineZeroLocus := @_root_.main

/--
[affineZeroLocus_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ZariskiClosedDef.lean)
-/
@[path]
private lemma affineZeroLocus_mono_path
  {n : ℕ}
  [CommRing k]
  {S T : Set (MvPolynomial (Fin n) k)}
-- given
  (h : S ⊆ T) :
-- imply
  AffineZeroLocus k T ⊆ AffineZeroLocus k S := by
-- proof
  intro p hp f hf
  exact hp f (h hf)


-- created on 2026-10-23
-- updated on 2026-12-30