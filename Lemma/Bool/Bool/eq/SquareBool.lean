import Theorem.Algebra.Power.Part2
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Bool.eq.SquareBool)
- [comm](?lemma=Bool.Bool.eq.SquareBool)
-/
@[path, comm]
private lemma main
  [Decidable p] :
-- imply
  Bool.toNat p = (Bool.toNat p)² := by
-- proof
  by_cases h : p <;>
    simp [h]


-- created on 2018-03-10
