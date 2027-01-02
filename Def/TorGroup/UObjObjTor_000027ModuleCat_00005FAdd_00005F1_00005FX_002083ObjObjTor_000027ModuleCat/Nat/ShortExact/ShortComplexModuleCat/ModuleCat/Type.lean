module
public import Def.ShortExactTorChainSC.ShortExact.ShortComplexModuleCat.ModuleCat.Type
public import Def.ObjObjTor'ModuleCatObj_MethodChainingMapHomologicalComplexObjTR.Nat.ModuleCat.ModuleCat.Type
@[expose] public section
open CategoryTheory Category MonoidalCategory


noncomputable def TorGroup.connectingHom.{u}
    (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R)
    (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact)
    (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) (n + 1)).obj M).obj S.X₃ ⟶
    ((Tor' (ModuleCat.{u} R) n).obj M).obj S.X₁ :=
  (torIso R M S.X₃ (n + 1)).hom ≫
  (torChainSE R M S hS).δ (n + 1) n rfl ≫
  (torIso R M S.X₁ n).inv
