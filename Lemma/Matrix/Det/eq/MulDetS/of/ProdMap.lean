module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.LagrangianExtension
open Oriflamme
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[extend_lagrangian_auto_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
@[path]
private lemma main
  [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']
  [AddCommGroup V] [Module k V]
  [Module.Free k U]
  [Module.Free k U']
  [Module.Finite k U]
  [Module.Finite k U']
  {e : (U × U') ≃ₗ[k] V}
  {α : U ≃ₗ[k] U}
  {β : U' ≃ₗ[k] U'} :
-- imply
  let h : V →ₗ[k] V :=
    e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap
  LinearMap.det h = LinearMap.det α.toLinearMap * LinearMap.det β.toLinearMap := by
-- proof
  show LinearMap.det (e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap)
    ∘ₗ e.symm.toLinearMap) = _
  rw [LinearMap.det_conj]
  exact LinearMap.det_prodMap α.toLinearMap β.toLinearMap


/--
[extend_lagrangian_auto_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
public abbrev Oriflamme.extend_lagrangian_auto_det := @_root_.main



/--
[extend_lagrangian_auto_det_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
@[path]
private lemma extend_lagrangian_auto_det_one_path
  [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']
  [AddCommGroup V] [Module k V]
  [Module.Free k U]
  [Module.Free k U']
  [Module.Finite k U]
  [Module.Finite k U']
  {e : (U × U') ≃ₗ[k] V}
  {α : U ≃ₗ[k] U}
  {β : U' ≃ₗ[k] U'}
-- given
  (hβ : LinearMap.det β.toLinearMap = (LinearMap.det α.toLinearMap)⁻¹) :
-- imply
  let h : V →ₗ[k] V :=
    e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap
  LinearMap.det h = 1 := by
-- proof
  show LinearMap.det (e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ
      e.symm.toLinearMap) = 1
  rw [main, hβ]
  exact mul_inv_cancel₀ (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)


/--
[extend_lagrangian_auto_det_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
public abbrev Oriflamme.extend_lagrangian_auto_det_one := @_root_.extend_lagrangian_auto_det_one_path



/--
[extend_lagrangian_auto_restricts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
@[path]
private lemma extend_lagrangian_auto_restricts_path
  [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']
  [AddCommGroup V] [Module k V]
  {e : (U × U') ≃ₗ[k] V}
  {α : U ≃ₗ[k] U}
  {β : U' ≃ₗ[k] U'} :
-- imply
  let h : V →ₗ[k] V :=
    e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap
  ∀ u : U, h (e (u, 0)) = e (α u, 0) := by
-- proof
  intro h u
  show (e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap)
    (e (u, 0)) = e (α u, 0)
  simp only [LinearMap.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply,
    LinearEquiv.coe_coe, map_zero]


/--
[extend_lagrangian_auto_restricts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
public abbrev Oriflamme.extend_lagrangian_auto_restricts := @_root_.extend_lagrangian_auto_restricts_path



/--
[extend_lagrangian_auto_isometry](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/LagrangianExtension.lean)
-/
@[path]
private lemma extend_lagrangian_auto_isometry_path
  [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U']
  [AddCommGroup V] [Module k V]
  {e : (U × U') ≃ₗ[k] V}
  {α : U ≃ₗ[k] U}
  {β : U' ≃ₗ[k] U'}
  {B : V →ₗ[k] V →ₗ[k] k}
-- given
  (hU_iso : ∀ u₁ u₂ : U, B (e (u₁, 0)) (e (u₂, 0)) = 0)
  (hU'_iso : ∀ u'₁ u'₂ : U', B (e (0, u'₁)) (e (0, u'₂)) = 0)
  (hadj : ∀ (u : U) (u' : U'), B (e (α u, 0)) (e (0, β u')) = B (e (u, 0)) (e (0, u')))
  (hadj' : ∀ (u' : U') (u : U), B (e (0, β u')) (e (α u, 0)) = B (e (0, u')) (e (u, 0))) :
-- imply
  let h : V →ₗ[k] V :=
    e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap
  ∀ v w : V, B (h v) (h w) = B v w := by
-- proof
  intro h v w
  suffices ∀ (p q : U × U'),
    B (e (α p.1, β p.2)) (e (α q.1, β q.2)) = B (e p) (e q) by
    have hv : h v = e (α (e.symm v).1, β (e.symm v).2) := by
      show (e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap) v = _
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    have hw : h w = e (α (e.symm w).1, β (e.symm w).2) := by
      show (e.toLinearMap ∘ₗ (α.toLinearMap.prodMap β.toLinearMap) ∘ₗ e.symm.toLinearMap) w = _
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    rw [hv, hw, this, e.apply_symm_apply, e.apply_symm_apply]
  intro p q
  have hdec : ∀ (a : U) (b : U'), e (a, b) = e (a, 0) + e (0, b) := by
    intro a b
    have : (a, b) = (a, (0 : U')) + ((0 : U), b) := by ext <;> simp
    rw [this, map_add]
  rw [hdec (α p.1) (β p.2), hdec (α q.1) (β q.2)]
  rw [show p = (p.1, p.2) from Prod.mk.eta.symm, hdec p.1 p.2,
    show q = (q.1, q.2) from Prod.mk.eta.symm, hdec q.1 q.2]
  simp only [map_add, LinearMap.add_apply]
  rw [hU_iso (α p.1) (α q.1), hU_iso p.1 q.1,
    hU'_iso (β p.2) (β q.2), hU'_iso p.2 q.2,
    hadj p.1 q.2, hadj' p.2 q.1]


-- created on 2026-10-23
-- updated on 2026-12-30