module
import all Def.v1.Atlas.LieGroups.code.TranslationFunctors
public import Def.v1.Atlas.LieGroups.code.TranslationFunctors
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

set_option linter.unusedSectionVars false in
theorem charEigenspace_closed_uea (u : UniversalEnvelopingAlgebra R 𝔤) {m : M}
  (h_m : m ∈ charEigenspace act χ) :
  act u m ∈ charEigenspace act χ := by
  intro z
  have h1 : (act (↑z)) ((act u) m) =
      (act ((↑z : UniversalEnvelopingAlgebra R 𝔤) * u)) m := by
    rw [map_mul]; rfl
  have hc : (z : UniversalEnvelopingAlgebra R 𝔤) * u =
      u * (z : UniversalEnvelopingAlgebra R 𝔤) :=
    ((Subalgebra.mem_center_iff.mp z.property) u).symm
  have h2 : (act (u * (↑z : UniversalEnvelopingAlgebra R 𝔤))) m =
      (act u) ((act (↑z)) m) := by
    rw [map_mul]; rfl
  rw [h1, hc, h2, h_m z, (act u).map_smul]
