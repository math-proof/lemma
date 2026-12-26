module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ideal_span_pair_eq_span_gcd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Integers.lean)
-/
@[path]
private lemma main
  {a b : ℤ} :
-- imply
  Ideal.span {a, b} = Ideal.span {(a.gcd b : ℤ)} := by
-- proof
  rw [Int.coe_gcd]
  exact (span_gcd a b).symm

/--
[ideal_span_pair_eq_span_gcd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Integers.lean)
-/
public abbrev Integers.ideal_span_pair_eq_span_gcd := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
