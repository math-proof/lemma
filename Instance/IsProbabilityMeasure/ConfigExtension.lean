module
public import Def.StatisticalMechanics.Code.Foundations.Kolmogorov.Part2
@[expose] public section
open MeasureTheory

namespace StatMech.Kolmogorov

section

variable {E : Type*} (μ : E → Measure Bool) [∀ e, IsProbabilityMeasure (μ e)]

instance : IsProbabilityMeasure (configExtension μ) := by
  unfold configExtension; infer_instance

end

end StatMech.Kolmogorov
