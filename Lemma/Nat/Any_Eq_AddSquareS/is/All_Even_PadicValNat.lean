module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[sum_of_two_squares_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FactorizationNoetherian.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  (∃ x y : ℕ, n = x² + y²) ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
-- proof
  Nat.eq_sq_add_sq_iff

/--
[sum_of_two_squares_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FactorizationNoetherian.lean)
-/
public abbrev FactorizationNoetherian.sum_of_two_squares_iff := @_root_.main


-- created on 2026-10-24
-- updated on 2026-12-26
