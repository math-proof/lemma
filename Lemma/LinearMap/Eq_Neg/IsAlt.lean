module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=LinearMap.Eq_Neg.IsAlt)

[isAlt_skew](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinHermitianProps.lean)
-/
@[path]
private lemma main
  [Field k]
  [Invertible (2 : k)]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
  {x y : V}
-- given
  (h : B.IsAlt) :
-- imply
  B x y = -B y x := by
-- proof
  have h1 := h (x + y)
  simp only [map_add, LinearMap.add_apply] at h1
  rw [h x, h y, zero_add, add_zero] at h1
  rw [add_comm] at h1
  exact add_eq_zero_iff_eq_neg.mp h1


-- created on 2026-10-23
-- updated on 2026-12-20
