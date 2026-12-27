module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Building.AptIsCoxeterProof
open ChamberComplex AptIsCoxeterProof


/-- Promote `PreApartmentData` to a full `ApartmentSystem` using the Tits theorem
and the thickness-implies-apartment-structure hypotheses. -/
@[expose]
public def AptIsCoxeterProof.PreApartmentData.toApartmentSystem [DecidableEq V]
  {K : ChamberComplex V} (pre : PreApartmentData K) (hThick : K.IsThick)
  (tits_thm : TitsTheoremHyp V)
  (thickness_implies_apt : ThicknessImpliesAptStructureHyp V) : ApartmentSystem K where
  apartments := pre.apartments
  nonempty_apartments := pre.nonempty_apartments
  sub := pre.sub
  contains_pair := pre.contains_pair
  iso_exists := pre.iso_exists
  maximal_in_apt_is_maximal := pre.maximal_in_apt_is_maximal
  gallery_convex := pre.gallery_convex
  building_maximal_in_apt_is_apt_maximal := pre.building_maximal_in_apt_is_apt_maximal
  apt_nonempty := pre.apt_nonempty
  iso_bijective := pre.iso_bijective
  apt_is_coxeter := by
    intro A hA
    obtain ⟨cc, hcc, hthin, hsf⟩ := thickness_implies_apt K hThick pre A hA
    obtain ⟨B_idx, M, φ, h_inj, h_surj, h_adj⟩ := tits_thm cc hthin hsf
    refine ⟨B_idx, M, cc, hcc, φ, ?_, ?_, ?_, hthin⟩
    ·
      intro C hC D hD hφ
      exact h_inj C (by simpa [hcc] using hC) D (by simpa [hcc] using hD) hφ
    ·
      intro w
      obtain ⟨C, hC, hφ⟩ := h_surj w
      exact ⟨C, by simpa [hcc] using hC, hφ⟩
    ·
      intro C C' hAdj
      exact h_adj C C' (by simpa [hcc] using hAdj)

/-- The apartment set of `pre.toApartmentSystem` is exactly `pre.apartments`. -/
public lemma AptIsCoxeterProof.PreApartmentData.toApartmentSystem_apartments [DecidableEq V]
  {K : ChamberComplex V} (p : PreApartmentData K) (h : K.IsThick)
  (t : TitsTheoremHyp V) (w : ThicknessImpliesAptStructureHyp V) :
  (p.toApartmentSystem h t w).apartments = p.apartments := rfl

/--
[PreApartmentData.toApartmentSystem_apartments](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/AptIsCoxeterProof.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : ChamberComplex V}
  {pre : PreApartmentData K}
  {tits_thm : TitsTheoremHyp V}
  {thickness_implies_apt : ThicknessImpliesAptStructureHyp V}
-- given
  (hThick : K.IsThick) :
-- imply
  (pre.toApartmentSystem hThick tits_thm thickness_implies_apt).apartments = pre.apartments :=
-- proof
  AptIsCoxeterProof.PreApartmentData.toApartmentSystem_apartments pre hThick tits_thm thickness_implies_apt


-- created on 2026-10-23
-- updated on 2026-12-27
