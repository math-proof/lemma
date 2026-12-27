module
public import Mathlib
@[expose] public section


namespace GeometryOfNumbers

abbrev convexBody (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    Set (NumberField.mixedEmbedding.mixedSpace K) :=
  NumberField.mixedEmbedding.convexBodySum K t

end GeometryOfNumbers
