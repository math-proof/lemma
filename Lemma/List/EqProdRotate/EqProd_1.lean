module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[list_prod_rotate_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CyclicRotation.lean)
-/
@[path]
private lemma main
  [Group G]
  {w : List G}
  {k : ℕ}
-- given
  (h_w : w.prod = 1) :
-- imply
  (w.rotate k).prod = 1 :=
-- proof
  List.prod_rotate_eq_one_of_prod_eq_one h_w k

/--
[list_prod_rotate_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CyclicRotation.lean)
-/
public abbrev CoxeterGroup.list_prod_rotate_eq_one := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
