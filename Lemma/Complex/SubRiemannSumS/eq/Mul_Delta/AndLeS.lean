import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part3
open BoundedInterval TaggedPartition
@[path]
private lemma main
  {I: BoundedInterval}
  {n:ℕ}
  {P: TaggedPartition I n}
  {f: ℝ → ℝ}
  {k: Fin n}
  {t: ℝ}
-- given
  (h₀: P.x k.castSucc ≤ t ∧ t ≤ P.x k.succ) :
-- imply
  (P.changeTag k t h₀).RiemannSum f - P.RiemannSum f = (f t - f (P.x_tag k)) * P.delta k :=
-- proof
  TaggedPartition.RiemannSum_changeTag_sub P f k t h₀


-- created on 2026-10-22
-- updated on 2027-01-01
