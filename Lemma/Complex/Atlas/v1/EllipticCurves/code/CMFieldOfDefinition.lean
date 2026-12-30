module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.EllipticCurves.code.CMFieldOfDefinition
open Matrix.SpecialLinearGroup Matrix CongruenceSubgroup CMFieldOfDefinition
open scoped MatrixGroups
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Gamma_le_Gamma1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/CMFieldOfDefinition.lean)
-/
@[path]
private lemma main
  {N : ℕ} :
-- imply
  Gamma N ≤ Gamma1 N := by
-- proof
  intro γ hγ
  rw [Gamma_mem] at hγ
  rw [Gamma1_mem]
  exact ⟨hγ.1, hγ.2.2.2, hγ.2.2.1⟩


-- created on 2026-10-23
-- updated on 2026-12-30