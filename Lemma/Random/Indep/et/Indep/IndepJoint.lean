import Mathlib.Probability.Independence.Basic
import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Initialize.Tactic.Attr.Basic
open ProbabilityTheory MeasureTheory


/--
attribute generated:
- [path](?lemma=Random.Indep.et.Indep.IndepJoint)
- [And.left](?lemma=Random.Indep.IndepJoint.fst)
- [And.right](?lemma=Random.Indep.IndepJoint.snd)
-/
@[path, And.left, And.right]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α] [ReferenceMeasure β] [ReferenceMeasure γ]
  {π : Measure Ω}
  {x : Ω → α} {y : Ω → β} {z : Ω → γ}
-- given
  (h : (x, y) ⟂ᵢ[π] z) :
-- imply
  x ⟂ᵢ[π] z ∧ y ⟂ᵢ[π] z :=
-- proof
  ⟨h.comp measurable_fst measurable_id, h.comp measurable_snd measurable_id⟩


-- created on 2026-09-19
