module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.ModularInvariants
open Complex ModularInvariants
open scoped UpperHalfPlane
public section


/--
[Δ_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularInvariants.lean)
-/
@[path]
private lemma Δ_eq
  (τ : ℍ) :
-- imply
  Δ τ = g₂ τ ^ 3 - 27 * g₃ τ ^ 2 :=
-- proof
  rfl

/--
[j_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ModularInvariants.lean)
-/
@[path]
private lemma j_eq
  {τ : ℍ} :
-- imply
  j τ = 1728 * (ComplexLattice.ofUpperHalfPlane τ).g₂ ^ 3 / (ComplexLattice.ofUpperHalfPlane τ).discriminantLattice :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-11-30
