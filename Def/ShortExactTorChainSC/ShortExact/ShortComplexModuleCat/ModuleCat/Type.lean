module
public import Def.ShortComplexChainComplexModuleCat_Nat.ShortComplexModuleCat.ModuleCat.Type
@[expose] public section
open CategoryTheory Category MonoidalCategory


noncomputable def torChainSE.{u}
    (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (torChainSC R M S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i => by
    let Pi := (torRes R M).complex.X i
    haveI : Module.Projective R Pi := Pi.projective_of_module_projective
    haveI : Module.Flat R Pi := Module.Flat.of_projective
    show (S.map (tensorLeft Pi)).ShortExact
    exact hS.map_of_exact (tensorLeft Pi))
