import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Initialize.Tactic.Attr.Basic
open MeasureTheory


/--
attribute generated:
- [path](?lemma=Random.MeasurableJoint.is.Measurable.Measurable)
- [comm](?lemma=Random.MeasurableJoint.is.Measurable.Measurable)
- [mp](?lemma=Random.MeasurableJoint.is.Measurable.Measurable)
- [mpr](?lemma=Random.MeasurableJoint.is.Measurable.Measurable)
-/
@[path, comm, mp, mpr]
private lemma main
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {x : Ω → α} {y : Ω → β} :
-- imply
  Measurable (x, y) ↔ Measurable x ∧ Measurable y := by
-- proof
  refine' ⟨fun hxy ↦ ⟨measurable_fst.comp hxy, measurable_snd.comp hxy⟩, _⟩
  rintro ⟨hx, hy⟩
  exact hx.prodMk hy


-- created on 2026-09-13
