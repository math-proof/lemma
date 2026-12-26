module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.QuantumGroupGeneral
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Coalgebra HopfAlgebra
open scoped TensorProduct


/--
[qAnalog_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumGroupGeneral.lean)
-/
@[path]
private lemma main
  [Field k]
  {q : k}
-- given
  (h : q - q⁻¹ ≠ 0) :
-- imply
  qAnalog q 1 = 1 := by
-- proof
  simp only [qAnalog, pow_one]
  exact div_self h

/--
[qAnalog_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumGroupGeneral.lean)
-/
public abbrev qAnalog_one := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
