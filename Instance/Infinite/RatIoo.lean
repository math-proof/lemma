module
public import Def.MeasureTheory.Measure.VitaliNonmeasurable
@[expose] public section


namespace MeasureTheory

instance : Infinite RatIoo :=
  Set.Ioo.infinite (by norm_num : (0 : Rat) < 1)

end MeasureTheory
