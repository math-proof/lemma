module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prod_group_mul_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/ProductGroups.lean)
-/
@[path]
private lemma main
  [Group G]
  [Group H]
  {g₁ g₂ : G}
-- given
  (h₀ h₁ : H) :
-- imply
  (g₁, h₀) * (g₂, h₁) = (g₁ * g₂, h₀ * h₁) := by
-- proof
  rfl

/--
[prod_group_mul_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/ProductGroups.lean)
-/
public abbrev ProductGroups.prod_group_mul_def := @_root_.main


-- created on 2026-10-24
-- updated on 2026-12-26
