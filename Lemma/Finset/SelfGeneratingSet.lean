module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SelfGeneratingSet.Part2
open MetaMathlibExt
open SelfGeneratingSet
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fixedPoint_isSG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma main
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C : Set Nat}
-- given
  (hC : FixedPoint F seed C) :
-- imply
  SG F seed C := by
-- proof
  constructor
  · exact (hC seed).mpr (Or.inl rfl)
  · intro f hf x hx
    exact (hC (f x)).mpr (Or.inr ⟨f, hf, x, hx, rfl⟩)


/--
[fixedPoint_isSG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.fixedPoint_isSG := @_root_.main


/--
[generated_isSG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma generated_isSG_path
  {F : Finset (Nat → Nat)}
  {seed : Nat} :
-- imply
  SG F seed (GeneratedSet F seed) := by
-- proof
  constructor
  · exact Gen.seed_mem
  · intro f hf x hx
    exact Gen.step x hx f hf


/--
[generated_isSG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.generated_isSG := @_root_.generated_isSG_path


/--
[generated_le_of_sg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma generated_le_of_sg_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {G : Set Nat}
-- given
  (hG : SG F seed G) :
-- imply
  GeneratedSet F seed ⊆ G := by
-- proof
  intro y hy
  have hgen : Gen F seed y := hy
  clear hy
  induction hgen with
  | seed_mem => exact hG.1
  | step w _ f hf ih => exact hG.2 f hf w ih


/--
[generated_le_of_sg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.generated_le_of_sg := @_root_.generated_le_of_sg_path


/--
[generated_fixedPoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma generated_fixedPoint_path
  {F : Finset (Nat → Nat)}
  {seed : Nat} :
-- imply
  FixedPoint F seed (GeneratedSet F seed) := by
-- proof
  intro y
  constructor
  · intro hy
    have hgen : Gen F seed y := hy
    cases hgen with
    | seed_mem => exact Or.inl rfl
    | step w hw f hf => exact Or.inr ⟨f, hf, w, hw, rfl⟩
  · intro hy
    cases hy with
    | inl heq =>
      subst heq
      exact Gen.seed_mem
    | inr h =>
      obtain ⟨f, hf, x, hx, heq⟩ := h
      have hxg : Gen F seed x := hx
      subst heq
      exact Gen.step x hxg f hf


/--
[generated_fixedPoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.generated_fixedPoint := @_root_.generated_fixedPoint_path


/--
[fixedPoint_eq_generated](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma fixedPoint_eq_generated_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C : Set Nat}
-- given
  (hg : StrictGrowth F)
  (hC : FixedPoint F seed C) :
-- imply
  C = GeneratedSet F seed := by
-- proof
  have hSG : SG F seed C := main hC
  have key : ∀ n, n ∈ C → Gen F seed n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro hn
      have hor : n = seed ∨ ∃ f ∈ F, ∃ x ∈ C, f x = n := (hC n).mp hn
      cases hor with
      | inl heq =>
        subst heq
        exact Gen.seed_mem
      | inr h =>
        obtain ⟨f, hf, x, hx, heq⟩ := h
        have hlt : x < f x := hg f hf x
        have hlt' : x < n := heq ▸ hlt
        have ihx : Gen F seed x := ihn x hlt' hx
        rw [← heq]
        exact Gen.step x ihx f hf
  apply Set.ext
  intro y
  constructor
  · intro hy
    exact key y hy
  · intro hy
    exact generated_le_of_sg_path hSG hy


/--
[fixedPoint_eq_generated](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.fixedPoint_eq_generated := @_root_.fixedPoint_eq_generated_path


/--
[generated_eq_sInter](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma generated_eq_sInter_path
  {F : Finset (Nat → Nat)}
  {seed : Nat} :
-- imply
  GeneratedSet F seed = Set.sInter {G | SG F seed G} := by
-- proof
  apply Set.ext
  intro y
  constructor
  · intro hy
    change ∀ G ∈ {G | SG F seed G}, y ∈ G
    intro G hG
    have hGs : SG F seed G := hG
    exact generated_le_of_sg_path hGs hy
  · intro hy
    have hgenSG : SG F seed (GeneratedSet F seed) := generated_isSG_path
    have hmem : GeneratedSet F seed ∈ {G | SG F seed G} := hgenSG
    have hy' : ∀ G ∈ {G | SG F seed G}, y ∈ G := hy
    exact hy' _ hmem


/--
[generated_eq_sInter](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.generated_eq_sInter := @_root_.generated_eq_sInter_path


/--
[fixedPoint_eq_sInter](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma fixedPoint_eq_sInter_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C : Set Nat}
-- given
  (hg : StrictGrowth F)
  (hC : FixedPoint F seed C) :
-- imply
  C = Set.sInter {G | SG F seed G} := by
-- proof
  rw [fixedPoint_eq_generated_path hg hC, generated_eq_sInter_path]


/--
[fixedPoint_eq_sInter](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.fixedPoint_eq_sInter := @_root_.fixedPoint_eq_sInter_path


/--
[fixedPoint_isLeast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma fixedPoint_isLeast_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C : Set Nat}
-- given
  (hg : StrictGrowth F)
  (hC : FixedPoint F seed C) :
-- imply
  SG F seed C ∧ ∀ G, SG F seed G → C ⊆ G := by
-- proof
  constructor
  · exact main hC
  · intro G hG
    rw [fixedPoint_eq_generated_path hg hC]
    exact generated_le_of_sg_path hG


/--
[fixedPoint_isLeast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.fixedPoint_isLeast := @_root_.fixedPoint_isLeast_path


/--
[isLeast_eq_generated](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma isLeast_eq_generated_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C : Set Nat}
-- given
  (hC : SG F seed C)
  (hle : ∀ G, SG F seed G → C ⊆ G) :
-- imply
  C = GeneratedSet F seed := by
-- proof
  apply Set.ext
  intro y
  constructor
  · intro hy
    exact hle _ generated_isSG_path hy
  · intro hy
    exact generated_le_of_sg_path hC hy


/--
[isLeast_eq_generated](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
public abbrev MetaMathlibExt.SelfGeneratingSet.isLeast_eq_generated := @_root_.isLeast_eq_generated_path


/--
[fixedPoint_unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SelfGeneratingSet.lean)
-/
@[path]
private lemma fixedPoint_unique_path
  {F : Finset (Nat → Nat)}
  {seed : Nat}
  {C1 C2 : Set Nat}
-- given
  (hg : StrictGrowth F)
  (h0 : FixedPoint F seed C1)
  (h1 : FixedPoint F seed C2) :
-- imply
  C1 = C2 := by
-- proof
  rw [fixedPoint_eq_generated_path hg h1, fixedPoint_eq_generated_path hg h2]


-- created on 2026-10-20
-- updated on 2026-12-30