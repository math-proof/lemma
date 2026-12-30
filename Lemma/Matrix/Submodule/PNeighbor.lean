module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Submodule.PNeighbor
open Submodule
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[arePNeighbors_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Submodule/PNeighbor.lean)
-/
@[path]
private lemma main
  [CommRing R] [AddCommGroup M] [Module R M]
  {p : ℕ}
  {L₁ L₂ : Submodule R M} :
-- imply
  ArePNeighbors p L₁ L₂ ↔ ArePNeighbors p L₂ L₁ := by
-- proof
  unfold ArePNeighbors
  rw [inf_comm]
  aesop


/--
[arePNeighbors_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Submodule/PNeighbor.lean)
-/
public abbrev Submodule.arePNeighbors_comm := @_root_.main


/--
[not_arePNeighbors_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Submodule/PNeighbor.lean)
-/
@[path]
private lemma not_arePNeighbors_one_path
  [CommRing R] [AddCommGroup M] [Module R M]
  {L₁ L₂ : Submodule R M} :
-- imply
  ¬ArePNeighbors 1 L₁ L₂ := by
-- proof
  intro h
  exact Nat.not_prime_one h.1


-- created on 2026-10-20
-- updated on 2026-12-30