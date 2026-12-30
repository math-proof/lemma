module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.DirectLimits.Part2
open TopologicalSpace TopologicalSpace.DirectLimit
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[of_continuous](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirectLimits.lean)
-/
@[path]
private lemma main
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {f : ∀ i j, i ≤ j → X i → X j}
  {i : ι} :
-- imply
  Continuous (of X f i) :=
-- proof
  continuous_quotient_mk'.comp continuous_sigmaMk


/--
[of_continuous](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirectLimits.lean)
-/
public abbrev TopologicalSpace.DirectLimit.of_continuous := @_root_.main



/--
[of_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirectLimits.lean)
-/
@[path]
private lemma of_comp_path
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {f : ∀ i j, i ≤ j → X i → X j}
  {i j : ι}
  {x : X i}
-- given
  (h : i ≤ j) :
-- imply
  of X f j (f i j h x) = of X f i x := by
-- proof
  apply @Quotient.sound' _ (directLimitSetoid X f)
  exact (Relation.EqvGen.rel _ _ ⟨i, j, h, x, rfl, rfl⟩).symm


/--
[of_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirectLimits.lean)
-/
public abbrev TopologicalSpace.DirectLimit.of_comp := @_root_.of_comp_path



/--
[lift_continuous](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirectLimits.lean)
-/
@[path]
private lemma lift_continuous_path
  [Preorder ι]
  [TopologicalSpace Y]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {f : ∀ i j, i ≤ j → X i → X j}
-- given
  (ψ : ∀ i, X i → Y)
  (hψ_cont : ∀ i, Continuous (ψ i))
  (hψ_comp : ∀ i j (h : i ≤ j) (x : X i), ψ j (f i j h x) = ψ i x) :
-- imply
  Continuous (lift X f ψ hψ_comp) := by
-- proof
  unfold lift
  exact (continuous_sigma fun i => hψ_cont i).quotient_lift _


-- created on 2026-10-23
-- updated on 2026-12-30