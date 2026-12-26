module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Set Topology


/--
[baire_category_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BaireCategory.lean)
-/
@[path]
private lemma main
  [MetricSpace M]
  [CompleteSpace M]
  [Nonempty M]
  {C : ℕ → Set M}
-- given
  (h_c : ∀ n, IsClosed (C n))
  (h_U : ⋃ n, C n = univ) :
-- imply
  ∃ n, (interior (C n)).Nonempty :=
-- proof
  nonempty_interior_of_iUnion_of_closed h_c h_U

/--
[baire_category_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BaireCategory.lean)
-/
public abbrev baire_category_theorem := @_root_.main


-- created on 2026-10-24
-- updated on 2026-12-26
