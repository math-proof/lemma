module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CoherentSpecFinitelyGenerated
open CoherentSpecFinitelyGenerated
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lemma23_coherent_tilde_iff_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSpecFinitelyGenerated.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M] :
-- imply
  IsLocallyFinitelyGenerated R M ↔ Module.Finite R M := by
-- proof
  constructor
  ·
    rintro ⟨s, hs, hfin⟩
    exact Module.Finite.of_localizationSpan_finite s hs hfin
  ·
    intro hfg
    refine ⟨{1}, by simp, ?_⟩
    intro ⟨r, hr⟩
    simp at hr; subst hr
    exact Module.Finite.of_isLocalizedModule (Submonoid.powers (1 : R))
      (LocalizedModule.mkLinearMap (Submonoid.powers (1 : R)) M)


-- created on 2026-10-23
-- updated on 2026-12-30