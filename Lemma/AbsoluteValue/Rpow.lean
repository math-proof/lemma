module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.AbsoluteValue.Rpow
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[rpow_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/AbsoluteValue/Rpow.lean)
-/
@[path]
private lemma main
  [Semiring R]
  {c : ℝ}
-- given
  (v : AbsoluteValue R ℝ) (h₀ : c > 0) (h₁ : c ≤ 1) (x : R) :
-- imply
  v.rpow c h₀ h₁ x = v x ^ c := by
-- proof
  apply AbsoluteValue.rpow_apply

/--
[rpow_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/AbsoluteValue/Rpow.lean)
-/
public abbrev rpow_apply_eq := @_root_.main


-- created on 2026-10-09
-- updated on 2026-12-26
