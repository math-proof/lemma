module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.CenteredColoring
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isPhiCenter_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  {φ : G.Coloring C}
  {v : V} :
-- imply
  IsPhiCenter φ {v} v :=
-- proof
  ⟨Set.mem_singleton v, fun _ hw _ => Set.mem_singleton_iff.mp hw⟩


/--
[isPhiCenter_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
public abbrev SimpleGraph.isPhiCenter_singleton := @_root_.main


/--
[isCentered_of_injective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
@[path]
private lemma isCentered_of_injective_path
  {G : SimpleGraph V}
  {φ : G.Coloring C}
-- given
  (hinj : Function.Injective ⇑φ) :
-- imply
  IsCentered φ := by
-- proof
  intro s hs
  have hne : s.Nonempty := Set.nonempty_coe_sort.mp hs.nonempty
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, hv, fun w _ heq => hinj heq⟩


/--
[isCentered_of_injective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
public abbrev SimpleGraph.isCentered_of_injective := @_root_.isCentered_of_injective_path


/--
[selfColoring_isCentered](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
@[path]
private lemma selfColoring_isCentered_path
  {G : SimpleGraph V} :
-- imply
  IsCentered (SimpleGraph.selfColoring G) :=
-- proof
  isCentered_of_injective_path (SimpleGraph.selfColoring G) fun _ _ h => h


/--
[selfColoring_isCentered](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
public abbrev SimpleGraph.selfColoring_isCentered := @_root_.selfColoring_isCentered_path


/--
[isPhiCenter_iff_existsUnique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/CenteredColoring.lean)
-/
@[path]
private lemma isPhiCenter_iff_existsUnique_path
  {G : SimpleGraph V}
  {φ : G.Coloring C}
  {s : Set V}
  {v : V} :
-- imply
  IsPhiCenter φ s v ↔ v ∈ s ∧ ∃! u, u ∈ s ∧ φ u = φ v := by
-- proof
  constructor
  · rintro ⟨hmem, huniq⟩
    refine ⟨hmem, v, ⟨hmem, rfl⟩, ?_⟩
    rintro w ⟨hwmem, hweq⟩
    exact huniq w hwmem hweq
  · rintro ⟨hmem, u₀, ⟨_, _⟩, huniq⟩
    refine ⟨hmem, fun w hwmem hweq => ?_⟩
    have hw : w = u₀ := huniq w ⟨hwmem, hweq⟩
    have hv : v = u₀ := huniq v ⟨hmem, rfl⟩
    exact hw.trans hv.symm


-- created on 2026-10-20
-- updated on 2026-12-30