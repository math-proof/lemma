module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CanonicalBundleProjective.Part4
open KaehlerDifferential Module CanonicalSheafDef CanonicalBundleProj
open QCohProjective TwistSheaf
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[kahler_mvPolynomial_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma main
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.Free (PolyRing k n) (Ω[PolyRing k n⁄k]) :=
-- proof
  inferInstance


/--
[kahler_mvPolynomial_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev kahler_mvPolynomial_free := @_root_.main

/--
[canonicalModule_polyRing_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma canonicalModule_polyRing_eq_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  canonicalModule k (PolyRing k n) (n + 1) = ⋀[PolyRing k n]^(n + 1) (Ω[PolyRing k n⁄k]) :=
-- proof
  rfl


/--
[canonicalModule_polyRing_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev canonicalModule_polyRing_eq := @_root_.canonicalModule_polyRing_eq_path

/--
[canonicalModule_polyRing_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma canonicalModule_polyRing_finrank_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.finrank (PolyRing k n) (↥(canonicalModule k (PolyRing k n) (n + 1))) = 1 :=
-- proof
  canonicalModule_finrank_eq_one k (PolyRing k n) (n + 1)


/--
[canonicalModule_polyRing_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev canonicalModule_polyRing_finrank := @_root_.canonicalModule_polyRing_finrank_path

/--
[canonicalModule_polyRing_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma canonicalModule_polyRing_free_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.Free (PolyRing k n) (↥(canonicalModule k (PolyRing k n) (n + 1))) :=
-- proof
  canonicalModule_free k (PolyRing k n) (n + 1)
section CanonicalBundle
variable (k : Type u) [Field k] (n : ℕ)


/--
[canonicalModule_polyRing_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev canonicalModule_polyRing_free := @_root_.canonicalModule_polyRing_free_path

/--
[topExteriorPower_kahler_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma topExteriorPower_kahler_finrank_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.finrank (PolyRing k n) (⋀[PolyRing k n]^(n + 1) (Ω[PolyRing k n⁄k])) = 1 := by
-- proof
  rw [exteriorPower.finrank_eq, kahler_mvPolynomial_finrank, Nat.choose_self]


/--
[topExteriorPower_kahler_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev topExteriorPower_kahler_finrank := @_root_.topExteriorPower_kahler_finrank_path

/--
[topExteriorPower_kahler_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma topExteriorPower_kahler_free_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.Free (PolyRing k n) (⋀[PolyRing k n]^(n + 1) (Ω[PolyRing k n⁄k])) :=
-- proof
  inferInstance


/--
[topExteriorPower_kahler_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev topExteriorPower_kahler_free := @_root_.topExteriorPower_kahler_free_path

/--
[exteriorPower_kahler_finrank_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma exteriorPower_kahler_finrank_zero_path
  {k : Type u}
  [Field k]
  {n : ℕ}
  {p : ℕ}
-- given
  (hp : n + 1 < p) :
-- imply
  Module.finrank (PolyRing k n) (⋀[PolyRing k n]^p (Ω[PolyRing k n⁄k])) = 0 := by
-- proof
  rw [exteriorPower.finrank_eq, kahler_mvPolynomial_finrank, Nat.choose_eq_zero_of_lt hp]


/--
[exteriorPower_kahler_finrank_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev exteriorPower_kahler_finrank_zero := @_root_.exteriorPower_kahler_finrank_zero_path

/--
[exteriorPower_kahler_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma exteriorPower_kahler_finrank_path
  {k : Type u}
  [Field k]
  {n : ℕ}
  {p : ℕ} :
-- imply
  Module.finrank (PolyRing k n) (⋀[PolyRing k n]^p (Ω[PolyRing k n⁄k])) = Nat.choose (n + 1) p := by
-- proof
  rw [exteriorPower.finrank_eq, kahler_mvPolynomial_finrank]
end CanonicalBundle
section DirectSumRank
variable (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ)


/--
[exteriorPower_kahler_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev exteriorPower_kahler_finrank := @_root_.exteriorPower_kahler_finrank_path

/--
[finrank_direct_sum_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma finrank_direct_sum_free_path
  {R : Type u}
  [CommRing R]
  [Nontrivial R]
  {n : ℕ} :
-- imply
  Module.finrank R (Fin (n + 1) → R) = n + 1 := by
-- proof
  rw [Module.finrank_fin_fun]


/--
[finrank_direct_sum_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev finrank_direct_sum_free := @_root_.finrank_direct_sum_free_path

/--
[finrank_top_exterior_direct_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma finrank_top_exterior_direct_sum_path
  {R : Type u}
  [CommRing R]
  [Nontrivial R]
  {n : ℕ} :
-- imply
  Module.finrank R (⋀[R]^(n + 1) (Fin (n + 1) → R)) = 1 := by
-- proof
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_self]
end DirectSumRank
open QCohProjective TwistSheaf
variable (k : Type u) [Field k] (n : ℕ)


/--
[finrank_top_exterior_direct_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev finrank_top_exterior_direct_sum := @_root_.finrank_top_exterior_direct_sum_path


/--
[det_direct_sum_twist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma det_direct_sum_twist_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  (n + 1 : ℤ) * (-1 : ℤ) = -(↑n + 1 : ℤ) := by
-- proof
ring


/--
[det_direct_sum_twist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev CanonicalBundleProj.CanonicalBundleProj.det_direct_sum_twist := @_root_.det_direct_sum_twist_path


/--
[canonical_twist_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma canonical_twist_eq_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  (-(↑n + 1 : ℤ)) = -(↑(n + 1) : ℤ) := by
-- proof
  push_cast; ring


/--
[canonical_twist_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
public abbrev CanonicalBundleProj.CanonicalBundleProj.canonical_twist_eq := @_root_.canonical_twist_eq_path


/--
[kahler_mvPolynomial_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalBundleProjective.lean)
-/
@[path]
private lemma kahler_mvPolynomial_finrank_eq_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  Module.finrank (PolyRing k n) (Ω[PolyRing k n⁄k]) = n + 1 := by
-- proof
  apply kahler_mvPolynomial_finrank k n


-- created on 2026-10-23
-- updated on 2026-12-30