module
import all Def.v1.Atlas.LieGroups.code.TranslationFunctors.Part2
import all Def.v1.Atlas.LieGroups.code.TranslationFunctors
public import Def.v1.Atlas.LieGroups.code.TranslationFunctors.Part2
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/TranslationFunctors.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

variable {R : Type*} [CommRing R]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {M : Type*} [AddCommGroup M] [Module R M]

variable [LieRingModule 𝔤 M] [LieModule R 𝔤 M]

variable (act : UniversalEnvelopingAlgebra R 𝔤 →ₐ[R] Module.End R M)

variable (χ : ↥(Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)) →ₐ[R] R)

theorem restrictedUEAAction_compat
  (h_compat : ∀ (x : 𝔤) (m : M),
    act (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆)
  (x : 𝔤) (m : ↥(charEigenspaceLie act χ h_compat)) :
  restrictedUEAAction act χ h_compat (UniversalEnvelopingAlgebra.ι R x) m =
    ⁅x, m⁆ := by
  ext; simp [restrictedUEAAction]; exact h_compat x ↑m

theorem restrictedUEA_center_acts
  (h_compat : ∀ (x : 𝔤) (m : M),
    act (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆)
  (z : ↥(Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)))
  (m : ↥(charEigenspaceLie act χ h_compat)) :
  restrictedUEAAction act χ h_compat
    (z : UniversalEnvelopingAlgebra R 𝔤) m = χ z • m := by
  ext; simp [restrictedUEAAction]; exact m.property z
