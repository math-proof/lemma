module

public import Def.SubmoduleZMod_TorsionByIntPoint.Prop.Type

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

def WeierstrassCurve.Affine.Point.HasGaloisStableCofixedLine
    {R : Type*} (S : Type*) (K : Type*)
    [CommRing R] [CommRing S] [Field K] [DecidableEq K]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (W' : Affine R) (n : ℕ) : Prop :=
  ∃ N : Submodule (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n),
    N.IsGaloisStable S ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧
      ∀ σ : K ≃ₐ[S] K, ∀ x : Submodule.torsionBy ℤ (W'⁄K).Point n, σ • x - x ∈ N
