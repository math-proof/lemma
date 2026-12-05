/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/OppositeConjugacyInstance.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Instance.v1.Atlas.Buildings.code.GeometricAlgebra.FlagEquivalenceInstance
public import Lemma.Submodule.Any_EqMapToLinearMap.of.FinrankK

@[expose] public section

namespace GeometricAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]


/-- Two complements `C₁` and `C₂` to the same subspace `W` are linearly isomorphic,
via the composition of inclusion `C₁ ↪ V` with the linear projection `V ↠ C₂`
along `W`. -/
noncomputable def complIsomOfIsCompl (W C₁ C₂ : Submodule k V)
    (hc₁ : IsCompl W C₁) (hc₂ : IsCompl W C₂) : C₁ ≃ₗ[k] C₂ := by
  let π₂ := Submodule.linearProjOfIsCompl C₂ W hc₂.symm
  let φ : C₁ →ₗ[k] C₂ := π₂.comp C₁.subtype
  have hinj : Function.Injective φ := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply] at h
    have hxy : π₂ x = π₂ y := by exact_mod_cast h
    have hd : π₂ (x - y) = 0 := by simp [map_sub, hxy]
    have hker : x - y ∈ W := by
      change Submodule.projectionOnto C₂ W hc₂.symm (x - y) = 0 at hd
      exact (Submodule.projectionOnto_apply_eq_zero_iff hc₂.symm).mp hd
    have hC₁ : x - y ∈ C₁ := C₁.sub_mem hx hy
    have hbot : x - y ∈ (W ⊓ C₁ : Submodule k V) := Submodule.mem_inf.mpr ⟨hker, hC₁⟩
    rw [hc₁.inf_eq_bot, Submodule.mem_bot] at hbot
    ext; exact sub_eq_zero.mp hbot
  have hsurj : Function.Surjective φ := by
    intro ⟨c₂, hc₂_mem⟩
    let decomp := Submodule.prodEquivOfIsCompl W C₁ hc₁
    let pair := decomp.symm c₂
    have hpair : (pair.1 : V) + (pair.2 : V) = c₂ := by
      have := decomp.apply_symm_apply c₂
      rw [Submodule.coe_prodEquivOfIsCompl' W C₁ hc₁] at this; exact this
    use pair.2
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply]
    have hval : (pair.2 : V) = c₂ - (pair.1 : V) := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hpair
    rw [hval, map_sub]
    have π₂_c₂ : π₂ c₂ = ⟨c₂, hc₂_mem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hc₂.symm ⟨c₂, hc₂_mem⟩
    have π₂_w : π₂ (pair.1 : V) = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hc₂.symm ⟨(pair.1 : V), pair.1.property⟩
    rw [π₂_c₂, π₂_w, sub_zero]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- The linear automorphism of `V` that fixes `W` pointwise and sends the
complement `C₁` to the complement `C₂` via `complIsomOfIsCompl`. -/
noncomputable def swapComplement (W C₁ C₂ : Submodule k V)
    (hc₁ : IsCompl W C₁) (hc₂ : IsCompl W C₂) : V ≃ₗ[k] V :=
  let φ := complIsomOfIsCompl W C₁ C₂ hc₁ hc₂
  let decomp₁ := Submodule.prodEquivOfIsCompl W C₁ hc₁
  let decomp₂ := Submodule.prodEquivOfIsCompl W C₂ hc₂
  decomp₁.symm.trans (((LinearEquiv.refl k ↥W).prodCongr φ).trans decomp₂)


end GeometricAlgebra
