module
public import Abbrev.v1.Atlas.NumberTheoryI.code.Def2376
@[expose] public section
open CategoryTheory Category MonoidalCategory


noncomputable def torChainSC.{u}
    (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((tR R).map S.f) (ComplexShape.down ℕ)).app
      (torRes R M).complex)
    ((NatTrans.mapHomologicalComplex ((tR R).map S.g) (ComplexShape.down ℕ)).app
      (torRes R M).complex)
    (by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp,
          ← Functor.map_comp, S.zero, Functor.map_zero]
      ext i; simp [NatTrans.mapHomologicalComplex])
