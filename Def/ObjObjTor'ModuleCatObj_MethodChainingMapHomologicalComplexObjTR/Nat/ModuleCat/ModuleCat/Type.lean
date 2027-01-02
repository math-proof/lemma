module
public import Abbrev.v1.Atlas.NumberTheoryI.code.Def2376
@[expose] public section
open CategoryTheory Category MonoidalCategory


noncomputable def torIso.{u}
    (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (A : ModuleCat.{u} R) (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).obj M).obj A ≅
    (HomologicalComplex.homologyFunctor _ _ n).obj
      (((tR R).obj A).mapHomologicalComplex _ |>.obj (torRes R M).complex) :=
  (torRes R M).isoLeftDerivedObj ((tR R).obj A) n
