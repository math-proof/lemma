module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Instance.SMul.Simeq.PointFracslash
public import Instance.DistribMulAction.Simeq.PointFracslash
public import Lemma.Int.SMul_SMul.PointFracslash
public import Initialize.Tactic.Attr.Basic
open Int WeierstrassCurve


@[path]
private lemma main
  [CommRing R] [CommRing S] [Field K] [DecidableEq K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  {W' : Affine R}
  {n : ℕ} {P : Affine.Point (W'⁄K)}
-- given
  (σ : K ≃ₐ[S] K)
  (h : P ∈ Submodule.torsionBy ℤ (Affine.Point (W'⁄K)) n) :
-- imply
  σ • P ∈ Submodule.torsionBy ℤ (Affine.Point (W'⁄K)) n := by
-- proof
  rw [Submodule.mem_torsionBy_iff] at h ⊢
  rw [← SMul_SMul.PointFracslash, h, smul_zero]


-- created on 2026-12-22
