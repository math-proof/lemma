import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped NumberField
open NumberField.InfinitePlace
set_option backward.isDefEq.respectTransparency.types false


/--
[finiteIndex_closure_range_of_lt_one_off_diagonal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Units.lean)
-/
@[path]
private lemma finiteIndex_closure_range_of_lt_one_off_diagonal
  [Field F] [NumberField F]
  {u : NumberField.InfinitePlace F → (𝓞 F)ˣ}
-- given
  (hu : ∀ v w : NumberField.InfinitePlace F, w ≠ v → w (u v) < 1) :
-- imply
  (Subgroup.closure (Set.range u)).FiniteIndex := by
-- proof
  sorry


-- created on 2026-10-20
-- updated on 2026-11-13
