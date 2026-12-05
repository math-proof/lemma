/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.PID
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

noncomputable section

open Submodule

namespace DegreeAdditivity

/-- The "torsion degree" of a module `M` over a domain `R`, defined as the length of its
torsion submodule. Plays the role of `ℓ(𝒯)` in the degree additivity statement. -/
def torsionDegree (R : Type*) (M : Type*)
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R (torsion R M)

end DegreeAdditivity
end
