module
public import Initialize.Tactic.Attr.Basic
public import Def.Topology.MetricSpace.GromovHyperbolic
open Metric


/--
[isDeltaHyperbolic_zero_of_subsingleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/GromovHyperbolic.lean)
-/
@[path]
private lemma main
  [PseudoMetricSpace X] [Subsingleton X] :
-- imply
  IsDeltaHyperbolic X 0 := by
-- proof
  refine ⟨le_refl 0, fun w x y z => ?_⟩
  rw [Subsingleton.elim x w, Subsingleton.elim y w, Subsingleton.elim z w, min_self, sub_zero]

/--
[IsDeltaHyperbolic.four_point](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/GromovHyperbolic.lean)
-/
@[path]
private lemma four_point
  [PseudoMetricSpace X]
  {δ : ℝ}
  {w x y z : X}
-- given
  (h : IsDeltaHyperbolic X δ) :
-- imply
  min (gromovProduct x y w) (gromovProduct y z w) - δ ≤ gromovProduct x z w :=
-- proof
  h.2 w x y z

/--
[IsDeltaHyperbolic.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/GromovHyperbolic.lean)
-/
@[path]
private lemma mono
  [PseudoMetricSpace X]
  {δ δ' : ℝ}
-- given
  (h : IsDeltaHyperbolic X δ)
  (hδ : δ ≤ δ') :
-- imply
  IsDeltaHyperbolic X δ' :=
-- proof
  ⟨h.1.trans hδ, fun w x y z => by
    linarith [four_point h (w := w) (x := x) (y := y) (z := z)]⟩

/--
[IsDeltaHyperbolic.nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/GromovHyperbolic.lean)
-/
@[path]
private lemma nonneg
  [PseudoMetricSpace X]
  {δ : ℝ}
-- given
  (h : IsDeltaHyperbolic X δ) :
-- imply
  δ ≥ 0 :=
-- proof
  h.1


-- created on 2026-10-20
-- updated on 2026-12-12
