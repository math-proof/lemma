module

public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[triangle_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/RealNumbers/AbsoluteValue.lean)
-/
@[path]
private lemma main
  {x y : ℝ} :
-- imply
  abs (x + y) ≤ abs x + abs y :=
-- proof
  abs_add_le x y

/--
[triangle_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/RealNumbers/AbsoluteValue.lean)
-/
public abbrev RealNumbers.triangle_inequality := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
