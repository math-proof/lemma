module
public import Def.Lean.ConstantInfo
@[expose] public section


instance : ToString Lean.ConstantVal := ⟨Lean.ConstantVal.toString⟩
