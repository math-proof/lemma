import Initialize.Tactic.Attr.Basic
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory


/--
attribute generated:
- [path](?lemma=Real.Integral.eq.Integral_UFnProd)
- [comm](?lemma=Real.Integral_UFnProd.eq.Integral)
-/
@[path, comm]
private lemma main
  [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SFinite μ] [SFinite ν]
  {f : α × β → E}
-- given
  (hf : Integrable f (μ.prod ν)) :
-- imply
  ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
-- proof
  integral_prod f hf


-- created on 2023-03-27
