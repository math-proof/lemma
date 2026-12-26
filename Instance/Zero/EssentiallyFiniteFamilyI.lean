module
public import Def.RingTheory.PowerSeries.InfiniteProducts2.Part4
@[expose] public section


namespace EssentiallyFiniteFamily

section

variable {K : Type*} [CommRing K]
variable {I M : Type*} [Zero M]

instance : Zero (EssentiallyFiniteFamily I M) where
  zero := zero

end

end EssentiallyFiniteFamily
