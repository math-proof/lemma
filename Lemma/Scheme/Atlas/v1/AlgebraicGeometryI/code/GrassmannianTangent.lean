module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.GrassmannianTangent.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Module (finrank)
open Grassmannian


/--
[chart_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma main
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
-- given
  (h₀ : IsCompl V V') :
-- imply
  chart V V' h₀ 0 = V := by
-- proof
  ext w
  simp only [chart, Submodule.mem_map, LinearMap.mem_graph_iff,
    LinearMap.zero_apply, LinearEquiv.coe_toLinearMap]
  constructor
  ·
    rintro ⟨⟨a, b⟩, hb, heq⟩
    change b = 0 at hb
    subst hb
    simp only [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero] at heq
    exact heq ▸ a.2
  ·
    intro hw
    exact ⟨⟨⟨w, hw⟩, 0⟩, rfl, by simp only [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]⟩

/--
[chart_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma chart_injective_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
-- given
  (h₀ : IsCompl V V') :
-- imply
  Function.Injective (chart V V' h₀) := by
-- proof
  intro φ ψ h
  simp only [chart] at h
  have hinj := (Submodule.prodEquivOfIsCompl V V' h₀).injective
  have hgraph : LinearMap.graph φ = LinearMap.graph ψ :=
    Submodule.map_injective_of_injective hinj h
  ext v
  exact congr_arg Subtype.val ((LinearMap.mem_graph_iff ψ (v, φ v)).1
    (hgraph ▸ (LinearMap.mem_graph_iff φ (v, φ v)).2 rfl))

/--
[tangentSpaceIso_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma tangentSpaceIso_apply_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
  {φ : V →ₗ[F] V'}
  {v : V}
-- given
  (h₀ : IsCompl V V') :
-- imply
  (tangentSpaceIso V V' h₀ φ) v = V.mkQ (φ v : W) := by
-- proof
  simp [tangentSpaceIso, LinearEquiv.arrowCongr_apply,
    Submodule.quotientEquivOfIsCompl]

/--
[tangentSpaceIso_independent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma tangentSpaceIso_independent_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V'₁ V'₂ : Submodule F W}
  {φ₁ : V →ₗ[F] V'₁}
  {φ₂ : V →ₗ[F] V'₂}
-- given
  (h₀ : IsCompl V V'₁)
  (h₁ : IsCompl V V'₂)
  (h₂ : ∀ v : V, V.mkQ (φ₁ v : W) = V.mkQ (φ₂ v : W)) :
-- imply
  tangentSpaceIso V V'₁ h₀ φ₁ = tangentSpaceIso V V'₂ h₁ φ₂ := by
-- proof
  ext v
  rw [tangentSpaceIso_apply_aux, tangentSpaceIso_apply_aux]
  exact h₂ v

/--
[complementChangeIso_factors](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma complementChangeIso_factors_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V'₁ V'₂ : Submodule F W}
  {φ : V →ₗ[F] V'₁}
-- given
  (h₀ : IsCompl V V'₁)
  (h₁ : IsCompl V V'₂) :
-- imply
  tangentSpaceIso V V'₂ h₁ (complementChangeIso V V'₁ V'₂ h₀ h₁ φ) = tangentSpaceIso V V'₁ h₀ φ := by
-- proof
  simp [complementChangeIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/--
[tangent_finrank_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma tangent_finrank_eq_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {S : Submodule k V} :
-- imply
  finrank k (S →ₗ[k] (V ⧸ S)) = finrank k S * finrank k (V ⧸ S) :=
-- proof
  Module.finrank_linearMap k k S (V ⧸ S)

/--
[tangent_finrank_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma tangent_finrank_formula_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {S : Submodule k V} :
-- imply
  finrank k (S →ₗ[k] (V ⧸ S)) = finrank k S * (finrank k V - finrank k S) := by
-- proof
  rw [tangent_finrank_eq_aux (F := F) (W := W) (k := k) (V := V) (S := S)]
  congr 1
  have h := S.finrank_quotient_add_finrank
  omega

/--
[tangent_finrank_explicit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma tangent_finrank_explicit_aux
  [Field F]
  [AddCommGroup W]
  [Module F W]
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {S : Submodule k V}
-- given
  (h₀ : finrank k S = d)
  (h₁ : finrank k V = n) :
-- imply
  finrank k (S →ₗ[k] (V ⧸ S)) = d * (n - d) := by
-- proof
  rw [tangent_finrank_formula_aux (F := F) (W := W) (k := k) (V := V) (S := S), h₀, h₁]

/--
[ideal_pow_succ_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma ideal_pow_succ_le_aux
  [CommRing R]
  {I : Ideal R}
  {n : ℕ} :
-- imply
  I ^ (n + 1) ≤ I ^ n :=
-- proof
  Ideal.pow_le_pow_right (Nat.le_succ n)

/--
[associatedGradedComponent.mk_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrassmannianTangent.lean)
-/
@[path]
private lemma mk_surjective_aux
  [CommRing R]
  {I : Ideal R}
  {n : ℕ} :
-- imply
  Function.Surjective (associatedGradedComponent.mk I n) :=
-- proof
  Submodule.mkQ_surjective _

public abbrev Grassmannian.chart_zero
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
-- given
  (hc : IsCompl V V') :
-- imply
  chart V V' hc 0 = V :=
-- proof
  main hc

public abbrev Grassmannian.chart_injective
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
-- given
  (hc : IsCompl V V') :
-- imply
  Function.Injective (chart V V' hc) :=
-- proof
  chart_injective_aux hc

public abbrev Grassmannian.tangentSpaceIso_apply
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V' : Submodule F W}
  {φ : V →ₗ[F] V'}
  {v : V}
-- given
  (hc : IsCompl V V') :
-- imply
  (tangentSpaceIso V V' hc φ) v = V.mkQ (φ v : W) :=
-- proof
  tangentSpaceIso_apply_aux hc

public abbrev Grassmannian.tangentSpaceIso_independent
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V'₁ V'₂ : Submodule F W}
  {φ₁ : V →ₗ[F] V'₁}
  {φ₂ : V →ₗ[F] V'₂}
-- given
  (h₁ : IsCompl V V'₁)
  (h₂ : IsCompl V V'₂)
  (hcompat : ∀ v : V, V.mkQ (φ₁ v : W) = V.mkQ (φ₂ v : W)) :
-- imply
  tangentSpaceIso V V'₁ h₁ φ₁ = tangentSpaceIso V V'₂ h₂ φ₂ :=
-- proof
  tangentSpaceIso_independent_aux h₁ h₂ hcompat

public abbrev Grassmannian.complementChangeIso_factors
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {V V'₁ V'₂ : Submodule F W}
  {φ : V →ₗ[F] V'₁}
-- given
  (h₁ : IsCompl V V'₁)
  (h₂ : IsCompl V V'₂) :
-- imply
  tangentSpaceIso V V'₂ h₂ (complementChangeIso V V'₁ V'₂ h₁ h₂ φ) = tangentSpaceIso V V'₁ h₁ φ :=
-- proof
  complementChangeIso_factors_aux h₁ h₂

public abbrev Grassmannian.tangent_finrank_eq
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {k : Type*}
  [Field k]
  {V : Type*}
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {Sub : Submodule k V} :
-- imply
  finrank k (Sub →ₗ[k] (V ⧸ Sub)) = finrank k Sub * finrank k (V ⧸ Sub) :=
-- proof
  tangent_finrank_eq_aux (F := F) (W := W) (k := k) (V := V) (S := Sub)

public abbrev Grassmannian.tangent_finrank_formula
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {k : Type*}
  [Field k]
  {V : Type*}
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {Sub : Submodule k V} :
-- imply
  finrank k (Sub →ₗ[k] (V ⧸ Sub)) = finrank k Sub * (finrank k V - finrank k Sub) := by
-- proof
  exact tangent_finrank_formula_aux (F := F) (W := W) (k := k) (V := V) (S := Sub)

public abbrev Grassmannian.tangent_finrank_explicit
  [Field F]
  [AddCommGroup W]
  [Module F W]
  {k : Type*}
  [Field k]
  {V : Type*}
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
  {Sub : Submodule k V}
-- given
  (hd : finrank k Sub = d)
  (hn : finrank k V = n) :
-- imply
  finrank k (Sub →ₗ[k] (V ⧸ Sub)) = d * (n - d) :=
-- proof
  tangent_finrank_explicit_aux (F := F) (W := W) (k := k) (V := V) (S := Sub) hd hn

public abbrev ideal_pow_succ_le
  [CommRing R]
  {I : Ideal R}
  {n : ℕ} :
-- imply
  I ^ (n + 1) ≤ I ^ n :=
-- proof
  ideal_pow_succ_le_aux

public abbrev associatedGradedComponent.mk_surjective
  [CommRing R]
  {I : Ideal R}
  {n : ℕ} :
-- imply
  Function.Surjective (associatedGradedComponent.mk I n) :=
-- proof
  mk_surjective_aux


-- created on 2026-10-23
-- updated on 2026-12-16
