/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/PBWLieSubmodBridge.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

noncomputable section

section AlgHomExt

variable {R : Type*} [CommRing R]

variable {L : Type*} [LieRing L] [LieAlgebra R L]

variable {M : Type*} [AddCommGroup M] [Module R M]

variable [LieRingModule L M] [LieModule R L M]

variable [Module (UniversalEnvelopingAlgebra R L) M]

variable [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]

def LieSubmodule.preservingSubalgebra (N : LieSubmodule R L M) :
    Subalgebra R (UniversalEnvelopingAlgebra R L) where
  carrier := {u | ∀ m ∈ N, u • m ∈ N}
  mul_mem' {a b} ha hb m hm := by rw [mul_smul]; exact ha _ (hb _ hm)
  one_mem' m hm := by simp [hm]
  add_mem' {a b} ha hb m hm := by rw [add_smul]; exact N.add_mem (ha _ hm) (hb _ hm)
  zero_mem' m hm := by simp [N.zero_mem]
  algebraMap_mem' r m hm := by rw [algebraMap_smul]; exact N.smul_mem r hm

set_option linter.unusedSectionVars false in

private theorem preservingSubalgebra_eq_top_aux
    (hcompat : ∀ (x : L) (m : M),
      ⁅x, m⁆ = (UniversalEnvelopingAlgebra.ι R (L := L) x) • m)
    (N : LieSubmodule R L M) : N.preservingSubalgebra = ⊤ := by
  rw [eq_top_iff]; intro u _
  let S := N.preservingSubalgebra
  let : LieRing S := LieRing.ofAssociativeRing
  let : LieAlgebra R S := LieAlgebra.ofAssociativeAlgebra
  let ιS : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι R x, fun m hm => by
      rw [← hcompat]; exact N.lie_mem hm⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun r x => by ext; simp [map_smul]
      map_lie' := fun {x y} => by
        ext; simp [LieRing.of_associative_ring_bracket] }
  let Ψ := UniversalEnvelopingAlgebra.lift R ιS
  have hΨ : S.val.comp Ψ = AlgHom.id R _ := by
    let : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    let : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [AlgHom.comp_apply, LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_id,
      id_eq, Subalgebra.coe_val, Ψ, UniversalEnvelopingAlgebra.lift_ι_apply, ιS]
    rfl
  have : S.val (Ψ u) = u := AlgHom.congr_fun hΨ u
  rw [← this]; exact (Ψ u).2

set_option linter.unusedSectionVars false in

def LieSubmodule.toUEASubmodule
    (hcompat : ∀ (x : L) (m : M),
      ⁅x, m⁆ = (UniversalEnvelopingAlgebra.ι R (L := L) x) • m)
    (N : LieSubmodule R L M) : Submodule (UniversalEnvelopingAlgebra R L) M where
  carrier := N.carrier
  add_mem' := N.add_mem'
  zero_mem' := N.zero_mem'
  smul_mem' u m hm := by
    have hu : u ∈ N.preservingSubalgebra :=
      (preservingSubalgebra_eq_top_aux hcompat N) ▸ trivial
    exact hu m hm

def LieSubmodule.ofUEASubmodule'
    (hcompat : ∀ (x : L) (m : M),
      ⁅x, m⁆ = (UniversalEnvelopingAlgebra.ι R (L := L) x) • m)
    (N : Submodule (UniversalEnvelopingAlgebra R L) M) : LieSubmodule R L M where
  carrier := N.carrier
  add_mem' := N.add_mem'
  zero_mem' := N.zero_mem'
  smul_mem' r m hm := by
    have h : (algebraMap R (UniversalEnvelopingAlgebra R L) r) • m ∈ N :=
      N.smul_mem (algebraMap R (UniversalEnvelopingAlgebra R L) r) hm
    rwa [algebraMap_smul] at h
  lie_mem {x m} hm := by
    rw [hcompat x m]
    exact N.smul_mem _ hm

end AlgHomExt
end
