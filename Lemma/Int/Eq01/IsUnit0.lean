module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[zero_eq_one_of_zero_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Rings.lean)
-/
@[path]
private lemma main
  [Ring R]
-- given
  (h : IsUnit (0 : R)) :
-- imply
  (0 : R) = 1 := by
-- proof
  obtain ⟨u, hu⟩ := h
  have h1 := u.mul_inv
  rwa [hu, zero_mul] at h1

/--
[zero_eq_one_of_zero_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Rings.lean)
-/
public abbrev Rings.zero_eq_one_of_zero_isUnit := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
