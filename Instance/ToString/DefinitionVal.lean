module
public import Def.DefinitionVal.String
@[expose] public section


instance : ToString Lean.DefinitionVal := ⟨Lean.DefinitionVal.toString⟩
