module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fiber_origin_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Blowups.lean)
-/
@[path]
private lemma main
  [Field k] :
-- imply
  Module.finrank k (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)² - 1}) = 2 := by
-- proof
  rw [finrank_quotient_span_eq_natDegree, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]

/--
[fiber_origin_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Blowups.lean)
-/
public abbrev fiber_origin_dim := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
