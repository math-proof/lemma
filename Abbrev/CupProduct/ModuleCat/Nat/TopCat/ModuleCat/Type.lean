module
public import Abbrev.CupProduct.CochainComplexModuleCat_Nat.TopCat.ModuleCat.Type
@[expose] public section


namespace CupProduct

/-- The $n$-th singular cohomology $H^n(X; G)$ as an $R$-module, defined as the
homology of the cochain complex `singCochains R G X` in degree $n$. -/
noncomputable abbrev singCohom (R : Type) [CommRing R]
    (G : ModuleCat.{0} R) (X : TopCat.{0}) (n : ℕ) :
    ModuleCat R :=
  (singCochains R G X).homology n

end CupProduct
