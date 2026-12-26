module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[quadratic_reciprocity_gauss](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/QuadraticReciprocity.lean)
-/
@[path]
private lemma main
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
-- given
  (h_p : p ≠ 2)
  (h_q : q ≠ 2)
  (h_pq : p ≠ q) :
-- imply
  legendreSym q (p : ℤ) * legendreSym p (q : ℤ) = (-1) ^ (p / 2 * (q / 2)) :=
-- proof
  legendreSym.quadratic_reciprocity h_p h_q h_pq

/--
[quadratic_reciprocity_gauss](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/QuadraticReciprocity.lean)
-/
public abbrev quadratic_reciprocity_gauss := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
