module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.FieldExtensionsGaloisRemaining
open FieldExtensionsGalois
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isSeparable_iff_minpoly_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensionsGaloisRemaining.lean)
-/
@[path]
private lemma main
  {F E : Type*}
  [Field F]
  [Field E]
  [Algebra F E]
  [Algebra.IsAlgebraic F E] :
-- imply
  Algebra.IsSeparable F E ↔ ∀ α : E, (minpoly F α).Separable := by
-- proof
  constructor
  · intro h α; exact Algebra.IsSeparable.isSeparable F α
  · intro h; exact ⟨fun α => h α⟩


-- created on 2026-10-23
-- updated on 2026-12-30