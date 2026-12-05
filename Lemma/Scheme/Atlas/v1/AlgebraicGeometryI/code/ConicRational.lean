module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ConicRational.Part3
open ConicRational


/--
[adjoinRoot_inv_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ConicRational.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {r : R} :
-- imply
  AdjoinRoot.of (invertPoly R r) r * AdjoinRoot.root (invertPoly R r) = 1 :=
-- proof
  AdjoinRoot.root_isInv r

/--
[hyperbola_xy_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ConicRational.lean)
-/
@[path]
private lemma hyperbola_xy_eq_one_aux
  [CommRing k] :
-- imply
  AdjoinRoot.of (hyperbolaPoly k) Polynomial.X * AdjoinRoot.root (hyperbolaPoly k) = 1 :=
-- proof
  main (R := Polynomial k) (r := Polynomial.X)

/--
[genus_conic_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ConicRational.lean)
-/
@[path]
private lemma genus_conic_eq_zero_aux :
-- imply
  genusDeg 2 = 0 :=
-- proof
  rfl

/--
[conic_genus_bridge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ConicRational.lean)
-/
@[path]
private lemma conic_genus_bridge_aux :
-- imply
  genusDeg 2 = RiemannRoch.genus 2 := by
-- proof
  unfold genusDeg RiemannRoch.genus
  rfl

/--
[powers_X_le_nonZeroDivisors](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ConicRational.lean)
-/
@[path]
private lemma powers_X_le_nonZeroDivisors_eq
  [Field k] :
-- imply
  Submonoid.powers (Polynomial.X : Polynomial k) ≤ nonZeroDivisors (Polynomial k) := by
-- proof
  apply ConicRational.powers_X_le_nonZeroDivisors k


lemma ConicRational.adjoinRoot_inv_relation
  [CommRing R]
  {r : R} :
  AdjoinRoot.of (invertPoly R r) r * AdjoinRoot.root (invertPoly R r) = 1 :=
  main

lemma ConicRational.hyperbola_xy_eq_one
  [CommRing k] :
  AdjoinRoot.of (hyperbolaPoly k) Polynomial.X * AdjoinRoot.root (hyperbolaPoly k) = 1 :=
  hyperbola_xy_eq_one_aux

lemma ConicRational.genus_conic_eq_zero :
  genusDeg 2 = 0 :=
  genus_conic_eq_zero_aux

lemma ConicRational.conic_genus_bridge :
  genusDeg 2 = RiemannRoch.genus 2 :=
  conic_genus_bridge_aux


-- created on 2026-10-23
-- updated on 2026-12-05
