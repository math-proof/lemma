module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.NumberTheoryI.code.GlobalCFT.Part3
public import Lemma.Nat.Atlas.v1.NumberTheoryI.code.GlobalCFT
open NumberField RayClassField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[norm_index_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2229.lean)
-/
@[path]
private lemma main
  {K : Type u}
  {L : Type u}
  [Field K]
  [NumberField K]
  [Field L]
  [NumberField L]
  [Algebra K L]
  [FiniteDimensional K L]
  [IsGalois K L]
  {𝔪 : Modulus K}
-- given
  (h_cond : Modulus.dvd (GlobalCFT.extensionConductor K L) 𝔪) :
-- imply
  (GlobalCFT.NormGroup K L 𝔪).index ≤ Module.finrank K L :=
-- proof
  GlobalCFT.theorem_22_29_norm_index_inequality K L 𝔪 h_cond


-- created on 2026-10-23
-- updated on 2026-12-30