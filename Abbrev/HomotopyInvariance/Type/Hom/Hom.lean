module
public import Mathlib.Algebra.Homology.Homotopy
@[expose] public section


namespace HomotopyInvariance

open CategoryTheory HomologicalComplex in
/-- **Definition 5.9** (Chain homotopy). A chain homotopy between two chain maps
`f₀, f₁ : C → D` is a family of maps `h : Cₙ → Dₙ₊₁` such that `dh + hd = f₁ - f₀`.
Realized here as Mathlib's `Homotopy` of `HomologicalComplex` maps. -/
abbrev ChainHomotopy.{v, u, u_1} {ι : Type u_1} {V : Type u} [Category.{v} V] [Preadditive V]
    {c : ComplexShape ι} {C D : HomologicalComplex V c} (f₀ f₁ : Quiver.Hom C D) : Type _ := Homotopy f₀ f₁

end HomotopyInvariance
