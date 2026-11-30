module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.Lemma32_4
open Set Function OrientationTheorem
public section


/--
[compact_subset_complement_eventually](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Lemma32_4.lean)
-/
@[path]
private lemma main
  [TopologicalSpace X]
  {A : ℕ → Set X}
  {K : Set X}
-- given
  (hA_closed : ∀ i, IsClosed (A i))
  (hA_decreasing : ∀ i, A (i + 1) ⊆ A i)
  (hK : IsCompact K)
  (hKA : K ⊆ (⋂ i, A i)ᶜ) :
-- imply
  ∃ i, K ⊆ (A i)ᶜ := by
-- proof
  apply OrientationTheorem.compact_subset_complement_eventually A hA_closed hA_decreasing K hK hKA


-- created on 2026-10-23
-- updated on 2026-11-30
