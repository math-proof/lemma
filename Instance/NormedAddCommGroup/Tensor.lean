module
public import Def.MeasureTheory.Integral.IntervalIntegral.Integrals.Part3
@[expose] public section


instance [NormedAddCommGroup α] : NormedAddCommGroup (Tensor α s) :=
  NormedAddCommGroup.induced _ _ (Tensor.toAddMonoidHom α s)
    (Tensor.equivFinArrow α s).injective
