module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Prop22PicCaCl
open FractionalIdeal nonZeroDivisors


/--
[Prop22.cartier_to_pic_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Prop22PicCaCl.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsDomain R] :
-- imply
  Function.Surjective (Prop22.cartierToPicHom R) := by
-- proof
  apply Function.Surjective.comp (ClassGroup.equivPic R).surjective
  intro y
  induction y using Quotient.inductionOn' with
  | h a => exact ⟨a, by rw [← ClassGroup.Quot_mk_eq_mk]; rfl⟩

/--
[Prop22.ker_cartier_to_pic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Prop22PicCaCl.lean)
-/
@[path]
private lemma ker_cartier_to_pic
  [CommRing R]
  [IsDomain R] :
-- imply
  (Prop22.cartierToPicHom R).ker = (Prop22.principalHom R).range := by
-- proof
  ext x
  simp only [MonoidHom.mem_ker, Prop22.cartierToPicHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, map_eq_one_iff _ (ClassGroup.equivPic R).injective,
    MonoidHom.mem_range]
  have hmk : (QuotientGroup.mk x : ClassGroup R) =
      ClassGroup.mk (K := FractionRing R) x := by
    rw [← ClassGroup.Quot_mk_eq_mk]; rfl
  constructor
  ·
    intro h
    have hq : (QuotientGroup.mk x : ClassGroup R) = 1 := by
      rwa [hmk]
    rwa [QuotientGroup.eq_one_iff] at hq
  ·
    intro h
    have hq : (QuotientGroup.mk x : ClassGroup R) = 1 := by
      rwa [QuotientGroup.eq_one_iff]
    rwa [hmk] at hq

/--
[prop22_picard_iso_classGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Prop22PicCaCl.lean)
-/
@[path]
private lemma prop22_picard_iso_classGroup
  [CommRing R]
  [IsDomain R] :
-- imply
  Nonempty (ClassGroup R ≃* CommRing.Pic R) :=
-- proof
  ⟨ClassGroup.equivPic R⟩

/--
[prop22_picard_iso_cartier_quotient_geometric](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Prop22PicCaCl.lean)
-/
@[path]
private lemma prop22_picard_iso_cartier_quotient_geometric
  [CommRing R]
  [IsDedekindDomain R] :
-- imply
  Nonempty (ClassGroup R ≃* CommRing.Pic R) :=
-- proof
  ⟨ClassGroup.equivPic R⟩


-- created on 2026-10-23
-- updated on 2026-12-13
