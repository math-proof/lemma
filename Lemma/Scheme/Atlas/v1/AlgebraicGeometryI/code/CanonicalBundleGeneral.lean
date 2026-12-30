module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleGeneral
open KaehlerDifferential Module
open Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[rank_kahler_polynomial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
@[path]
private lemma main
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.finrank (MvPolynomial (Fin (n+1)) k) (Ω[MvPolynomial (Fin (n+1)) k⁄k]) = n + 1 := by
-- proof
  rw [Module.finrank_eq_card_basis (mvPolynomialBasis k (Fin (n + 1))), Fintype.card_fin]


/--
[rank_kahler_polynomial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
public abbrev rank_kahler_polynomial := @_root_.main

/--
[det_kahler_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
@[path]
private lemma det_kahler_rank_one_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.finrank (MvPolynomial (Fin (n+1)) k) (⋀[MvPolynomial (Fin (n+1)) k]^(n + 1) (Ω[MvPolynomial (Fin (n+1)) k⁄k])) = 1 := by
-- proof
  rw [exteriorPower.finrank_eq, main, Nat.choose_self]


/--
[det_kahler_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
public abbrev det_kahler_rank_one := @_root_.det_kahler_rank_one_path

/--
[exterior_power_kahler_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
@[path]
private lemma exterior_power_kahler_rank_path
  {k : Type u}
  [Field k]
  {n : ℕ}
  {p : ℕ} :
-- imply
  Module.finrank (MvPolynomial (Fin (n+1)) k) (⋀[MvPolynomial (Fin (n+1)) k]^p (Ω[MvPolynomial (Fin (n+1)) k⁄k])) = Nat.choose (n + 1) p := by
-- proof
  rw [exteriorPower.finrank_eq, main]
section CanonicalBundleIso
open Set
variable (k : Type u) [Field k] (n : ℕ)


/--
[exterior_power_kahler_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
public abbrev exterior_power_kahler_rank := @_root_.exterior_power_kahler_rank_path

/--
[canonical_bundle_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
@[path]
private lemma canonical_bundle_free_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.Free (MvPolynomial (Fin (n+1)) k) (⋀[MvPolynomial (Fin (n+1)) k]^(n+1) (Ω[MvPolynomial (Fin (n+1)) k⁄k])) :=
-- proof
  inferInstance


/--
[canonical_bundle_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
public abbrev canonical_bundle_free := @_root_.canonical_bundle_free_path

/--
[canonical_bundle_free_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleGeneral.lean)
-/
@[path]
private lemma canonical_bundle_free_rank_one_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.Free (MvPolynomial (Fin (n+1)) k) (⋀[MvPolynomial (Fin (n+1)) k]^(n+1) (Ω[MvPolynomial (Fin (n+1)) k⁄k])) ∧ Module.finrank (MvPolynomial (Fin (n+1)) k) (⋀[MvPolynomial (Fin (n+1)) k]^(n+1) (Ω[MvPolynomial (Fin (n+1)) k⁄k])) = 1 := by
-- proof
  refine ⟨inferInstance, ?_⟩
  rw [exteriorPower.finrank_eq, finrank_eq_card_basis (mvPolynomialBasis k (Fin (n + 1))),
    Fintype.card_fin, Nat.choose_self]
end CanonicalBundleIso


-- created on 2026-10-23
-- updated on 2026-12-30