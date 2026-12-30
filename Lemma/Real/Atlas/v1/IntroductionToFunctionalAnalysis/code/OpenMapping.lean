module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.IntroductionToFunctionalAnalysis.code.OpenMapping
open Function
open OpenMapping
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[open_mapping_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/OpenMapping.lean)
-/
@[path]
private lemma main
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]
  [CompleteSpace V]
  [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]
  [CompleteSpace W]
  {T : V →L[𝕜] W}
-- given
  (hT : Surjective T) :
-- imply
  IsOpenMap T :=
-- proof
  T.isOpenMap hT


/--
[open_mapping_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/OpenMapping.lean)
-/
public abbrev open_mapping_theorem := @_root_.main

/--
[bijective_bounded_inverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/OpenMapping.lean)
-/
@[path]
private lemma bijective_bounded_inverse_path
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]
  [CompleteSpace V]
  [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]
  [CompleteSpace W]
  {T : V →L[𝕜] W}
-- given
  (hT : Bijective T) :
-- imply
  ∃ S : W →L[𝕜] V, (∀ w, T (S w) = w) ∧ (∀ v, S (T v) = v) := by
-- proof
  let e := continuousLinearEquivOfBijective T hT
  exact ⟨e.symm.toContinuousLinearMap,
    fun w => e.apply_symm_apply w,
    fun v => e.symm_apply_apply v⟩


-- created on 2026-10-23
-- updated on 2026-12-30