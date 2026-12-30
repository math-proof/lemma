module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.PellLucasNumber
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pellLucas_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PellLucasNumber.lean)
-/
@[path]
private lemma main
  :
-- imply
  pellLucas 0 = 2 :=
-- proof
  rfl


/--
[pellLucas_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PellLucasNumber.lean)
-/
public abbrev MetaMathlibExt.pellLucas_zero := @_root_.main


/--
[pellLucas_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PellLucasNumber.lean)
-/
@[path]
private lemma pellLucas_one_path
  :
-- imply
  pellLucas 1 = 2 :=
-- proof
  rfl


/--
[pellLucas_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PellLucasNumber.lean)
-/
public abbrev MetaMathlibExt.pellLucas_one := @_root_.pellLucas_one_path


/--
[pellLucas_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PellLucasNumber.lean)
-/
@[path]
private lemma pellLucas_add_two_path
  {n : Nat} :
-- imply
  pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30