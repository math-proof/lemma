import Initialize.Tactic.Attr.Basic
import Theorem.AlgebraicGeometry.EllipticCurve.NeronOggShafarevich.Part5

open scoped WeierstrassCurve.Affine

/--
[good_reduction_torsion_unramified](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/NeronOggShafarevich.lean)
-/
@[path]
private lemma good_reduction_torsion_unramified_eq
-- given
  (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (k : Type*) [Field k] [Algebra R k] [IsFractionRing R k]
  (E : WeierstrassCurve k) [E.IsElliptic] [E.HasGoodReduction R]
  (n : ℕ) [NeZero (n : IsLocalRing.ResidueField R)]
  (h₀ : Type*) [Field h₀] [Algebra k h₀]
  [IsSepClosure k h₀] [DecidableEq h₀]
  (𝒪 : ValuationSubring h₀)
  (h₁ : (𝒪.comap (algebraMap k h₀)).toSubring = (algebraMap R k).range) :
-- imply
  (∀ σ ∈ 𝒪.inertiaSubgroup k, ∀ P : (E⁄h₀).Point, (n : ℤ) • P = 0 →
    WeierstrassCurve.Affine.Point.map (σ : AlgEquiv k h₀ h₀).toAlgHom P = P) :=
-- proof
  MetaMathlibExt.good_reduction_torsion_unramified R k E n h₀ 𝒪 h₁


-- created on 2026-10-09
-- updated on 2026-12-30
