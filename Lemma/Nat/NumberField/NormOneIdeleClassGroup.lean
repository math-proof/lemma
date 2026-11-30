module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.NumberTheory.NumberField.NormOneIdeleClassGroup
open NumberField.TopologicalIdeleGroup
public section


/--
[normOne_mk_principalEmbedding](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/NormOneIdeleClassGroup.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
-- given
  (x : Kˣ) :
-- imply
  QuotientGroup.mk (s := normOnePrincipalIdeles K)
    ⟨principalEmbedding (NumberField.RingOfIntegers K) K x,
      principalIdeles_le_normOneIdeles ⟨x, rfl⟩⟩ = 1 := by
-- proof
  rw [QuotientGroup.eq_one_iff]
  exact ⟨x, rfl⟩


-- created on 2026-10-20
-- updated on 2026-11-30
