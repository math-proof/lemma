module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Subgroup MulAction ConjClasses
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isPGroup_iff_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/ClassEquation.lean)
-/
@[path]
private lemma main
  [Group G]
  [Finite G]
  {p : ℕ} [Fact (Nat.Prime p)] :
-- imply
  IsPGroup p G ↔ ∃ n : ℕ, Nat.card G = p ^ n :=
-- proof
  IsPGroup.iff_card


/--
[isPGroup_iff_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/ClassEquation.lean)
-/
public abbrev ClassEquation.isPGroup_iff_card := @_root_.main



/--
[group_of_order_p_sq_abelian](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/ClassEquation.lean)
-/
@[path]
private lemma group_of_order_p_sq_abelian_path
  [Group G]
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b : G}
-- given
  (hG : Nat.card G = p ^ 2) :
-- imply
  a * b = b * a :=
-- proof
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (G := G) hG).is_comm.comm a b


-- created on 2026-10-24
-- updated on 2026-12-30