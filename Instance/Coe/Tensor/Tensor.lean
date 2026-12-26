module
public import Def.Data.Tensor.Defs.Part3
@[expose] public section


instance [Coe α β] : Coe (Tensor α s) (Tensor β s) where
  coe X := X.map Coe.coe

instance [Coe α β] : Coe (NDArray α s) (NDArray β s) where
  coe X := X.map Coe.coe
