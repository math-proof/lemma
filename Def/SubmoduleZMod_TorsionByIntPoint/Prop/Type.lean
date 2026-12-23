module

public import Instance.SMul.Simeq.TorsionByIntPointFracslash
public import Instance.Module.ZMod.TorsionByIntPointFracslash

@[expose] public section

/-
Copyright (c) 2024 Imperial College London FLT project contributors.
Released under Apache 2.0 license.
Adapted from the Imperial College London FLT formalization
(https://github.com/ImperialCollegeLondon/FLT).
-/

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

def Submodule.IsGaloisStable
    {R : Type*} (S : Type*) {K : Type*}
    [CommRing R] [CommRing S] [Field K]
    [DecidableEq K] {W' : Affine R}
    [Algebra R S] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] {n : ℕ}
    (N : Submodule (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n)) : Prop :=
  ∀ (σ : K ≃ₐ[S] K), ∀ x ∈ N, σ • x ∈ N
