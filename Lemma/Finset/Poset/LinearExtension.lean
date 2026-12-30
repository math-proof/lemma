module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Poset.LinearExtension
open FinPoset
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_linearExtensions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma main
  [Fintype α] [PartialOrder α]
  {σ : α → Fin (Fintype.card α)} :
-- imply
  σ ∈ linearExtensions α ↔ Function.Bijective σ ∧ Monotone σ := by
-- proof
  simp only [linearExtensions, Finset.mem_filter, Finset.mem_univ, true_and]


/--
[mem_linearExtensions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
public abbrev FinPoset.mem_linearExtensions := @_root_.main


/--
[bijective_someLinearExtension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma bijective_someLinearExtension_path
  [Fintype α] [PartialOrder α] :
-- imply
  Function.Bijective (someLinearExtension α) :=
-- proof
  (linExtOrderIso α).toEquiv.bijective


/--
[bijective_someLinearExtension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
public abbrev FinPoset.bijective_someLinearExtension := @_root_.bijective_someLinearExtension_path


/--
[monotone_someLinearExtension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma monotone_someLinearExtension_path
  [Fintype α] [PartialOrder α] :
-- imply
  Monotone (someLinearExtension α) :=
-- proof
  fun _ _ h =>
    (linExtOrderIso α).monotone (toLinearExtension.monotone' h)


/--
[monotone_someLinearExtension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
public abbrev FinPoset.monotone_someLinearExtension := @_root_.monotone_someLinearExtension_path


/--
[nonempty_linearExtensions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma nonempty_linearExtensions_path
  [Fintype α] [PartialOrder α] :
-- imply
  (linearExtensions α).Nonempty :=
-- proof
  ⟨someLinearExtension α, by
    rw [main]
    exact ⟨bijective_someLinearExtension_path α, monotone_someLinearExtension_path α⟩⟩


/--
[nonempty_linearExtensions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
public abbrev FinPoset.nonempty_linearExtensions := @_root_.nonempty_linearExtensions_path


/--
[card_linearExtensions_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma card_linearExtensions_pos_path
  [Fintype α] [PartialOrder α] :
-- imply
  0 < (linearExtensions α).card :=
-- proof
  Finset.card_pos.mpr (nonempty_linearExtensions_path α)


/--
[card_linearExtensions_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
public abbrev FinPoset.card_linearExtensions_pos := @_root_.card_linearExtensions_pos_path


/--
[mem_maximalElements](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Poset/LinearExtension.lean)
-/
@[path]
private lemma mem_maximalElements_path
  [PartialOrder P]
  {A : Finset P}
  {x : P} :
-- imply
  x ∈ maximalElements A ↔ x ∈ A ∧ ∀ y ∈ A, x ≤ y → y = x := by
-- proof
  simp only [maximalElements, Finset.mem_filter]


-- created on 2026-10-20
-- updated on 2026-12-30