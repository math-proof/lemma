module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Def.MetaMathlibExt.FunctionRealS
@[expose] public section


namespace MetaMathlibExt

noncomputable def chebyshevMeasure : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioc (-1) 1)).withDensity
    (fun x => ENNReal.ofReal (chebyshevWeight x))

end MetaMathlibExt
