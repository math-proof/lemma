module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Instance.SMul.Simeq.PointFracslash
public import Instance.DistribMulAction.Simeq.PointFracslash
public import Initialize.Tactic.Attr.Basic
open WeierstrassCurve


@[path]
private lemma main
  [CommRing R] [CommRing S] [Field K]
  [DecidableEq K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  {W' : WeierstrassCurve.Affine R}
-- given
  (σ : K ≃ₐ[S] K)
  (m : ℤ)
  (P : Affine.Point (W'⁄K)) :
-- imply
  σ • (m • P) = m • (σ • P) :=
-- proof
  (WeierstrassCurve.Affine.Point.map σ.toAlgHom).map_zsmul m P


-- created on 2026-12-22
