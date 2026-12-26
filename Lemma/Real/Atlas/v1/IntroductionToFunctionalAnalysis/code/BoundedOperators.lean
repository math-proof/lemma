module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[bounded_operators_completeSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BoundedOperators.lean)
-/
@[path]
private lemma main
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]
  [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]
  [CompleteSpace W] :
-- imply
  CompleteSpace (V →L[𝕜] W) :=
-- proof
  inferInstance

/--
[bounded_operators_completeSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/BoundedOperators.lean)
-/
public abbrev bounded_operators_completeSpace
  {𝕜 : Type*}
  {V W : Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]
  [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]
  [CompleteSpace W] :
  CompleteSpace (V →L[𝕜] W) :=
  _root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
