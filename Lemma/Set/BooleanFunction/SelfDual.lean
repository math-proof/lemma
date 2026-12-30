module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Order.BooleanFunction.SelfDual
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[booleanFunctionDual_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
@[path]
private lemma main
  {n : Nat}
  {f : (Fin n → Bool) → Bool}
  {x : Fin n → Bool} :
-- imply
  booleanFunctionDual n f x = !(f (booleanVectorComplement n x)) :=
-- proof
  rfl


/--
[booleanFunctionDual_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
public abbrev MetaMathlibExt.booleanFunctionDual_apply := @_root_.main


/--
[booleanVectorComplement_complement](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
@[path]
private lemma booleanVectorComplement_complement_path
  {n : Nat}
  {x : Fin n → Bool} :
-- imply
  booleanVectorComplement n (booleanVectorComplement n x) = x := by
-- proof
  funext i
  simp [booleanVectorComplement]


/--
[booleanVectorComplement_complement](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
public abbrev MetaMathlibExt.booleanVectorComplement_complement := @_root_.booleanVectorComplement_complement_path


/--
[booleanFunctionDual_dual](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
@[path]
private lemma booleanFunctionDual_dual_path
  {n : Nat}
  {f : (Fin n → Bool) → Bool} :
-- imply
  booleanFunctionDual n (booleanFunctionDual n f) = f := by
-- proof
  funext x
  simp [booleanFunctionDual]


/--
[booleanFunctionDual_dual](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
public abbrev MetaMathlibExt.booleanFunctionDual_dual := @_root_.booleanFunctionDual_dual_path


/--
[selfDualMonotone_proj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/BooleanFunction/SelfDual.lean)
-/
@[path]
private lemma selfDualMonotone_proj_path
  {n : Nat}
  {i : Fin n} :
-- imply
  IsSelfDualMonotone n (fun x : Fin n → Bool => x i) := by
-- proof
  refine ⟨fun x y h => h i, ?_⟩
  funext x
  simp [booleanFunctionDual, booleanVectorComplement]


-- created on 2026-10-20
-- updated on 2026-12-30