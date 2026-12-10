module
public import Initialize.Tactic.Attr.Basic
public import Structure.NumberTheory.NumberField.HilbertClassField
open scoped NumberField
open NumberField


/--
[IsHilbertClassField.apply_maximal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/HilbertClassField.lean)
-/
@[path]
private lemma main
  {K L M : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [Field M] [NumberField M] [Algebra K M]
-- given
  (h : IsHilbertClassField K L)
  (hfin : FiniteDimensional K M)
  (hgal : IsAbelianGalois K M)
  (hfinU : ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 M) 𝔭.asIdeal)
  (hinfU : IsUnramifiedAtInfinitePlaces K M) :
-- imply
  Nonempty (M →ₐ[K] L) :=
-- proof
  h.maximal M hfin hgal hfinU hinfU


-- created on 2026-10-20
-- updated on 2026-12-10
