/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Topology/MetricSpace/GromovHyperbolic.lean -/
module

public import Theorem.Topology.MetricSpace.GromovHyperbolic
public import Lemma.Set.MetricSpace.GromovHyperbolic

open Set

public section

/-- Regression test for the Gromov-product basepoint ordering: from the public
`Metric.IsDeltaHyperbolic ℝ 0` hypothesis, the four-point inequality for the
tree-like configuration with basepoint `0` and points `-R, R, -R` follows
directly through `IsDeltaHyperbolic.four_point`. With the basepoint mistakenly
placed first in the definition, this configuration would force `R ≤ 0`. -/
example (h : Metric.IsDeltaHyperbolic ℝ 0) (R : ℝ) :
  min (Metric.gromovProduct (-R) R (0 : ℝ)) (Metric.gromovProduct R (-R) (0 : ℝ)) - 0 ≤
    Metric.gromovProduct (-R) (-R) (0 : ℝ) :=
  Set.MetricSpace.GromovHyperbolic.four_point h
    (w := 0) (x := -R) (y := R) (z := -R)

