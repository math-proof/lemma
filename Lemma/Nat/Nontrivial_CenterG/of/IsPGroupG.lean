module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[p_group_center_nontrivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/PGroups.lean)
-/
@[path]
private lemma main
  [Group G]
  [Finite G]
  [Nontrivial G]
  {p : ℕ} [Fact (Nat.Prime p)]
-- given
  (h_G : IsPGroup p G) :
-- imply
  Nontrivial (Subgroup.center G) :=
-- proof
  h_G.center_nontrivial

/--
[p_group_center_nontrivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/PGroups.lean)
-/
public abbrev PGroups.p_group_center_nontrivial := @_root_.main


-- created on 2026-10-24
-- updated on 2026-12-25
