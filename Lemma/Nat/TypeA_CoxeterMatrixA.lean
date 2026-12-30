module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.GLn.Part3
open GLnBuilding
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[typeA](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLn.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : Nat} :
-- imply
  TypeA n (coxeterMatrixA n) := by
-- proof
  refine ⟨fun i => by simp [coxeterMatrixA], fun i j hij => ?_, fun i j => ?_⟩
  ·
    simp only [coxeterMatrixA, ite_eq_right hij]
    split_ifs with h
    ·
      right
      rfl
    ·
      left
      rfl
  ·
    simp only [coxeterMatrixA]
    split_ifs <;> first | rfl | (exfalso; omega)


-- created on 2026-10-24
-- updated on 2026-12-30