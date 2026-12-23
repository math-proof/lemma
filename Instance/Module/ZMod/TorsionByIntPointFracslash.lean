module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Module.Torsion.Basic
@[expose] public section


namespace WeierstrassCurve.Affine.Point

noncomputable instance instModuleZModTorsionBy
    {R : Type*} {K : Type*} [CommRing R] [Field K]
    [DecidableEq K] {W' : Affine R} [Algebra R K] (n : ℕ) :
    Module (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n) :=
  AddCommGroup.zmodModule fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℤ n x]
    exact Submodule.smul_torsionBy _ x

end WeierstrassCurve.Affine.Point
