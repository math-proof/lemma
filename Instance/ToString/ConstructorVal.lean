module
public import Lean
public import Instance.Lean.ConstructorVal
public import Def.ConstructorVal.String
@[expose] public section
open Lean in


instance : ToString ConstructorVal where
  toString := ConstructorVal.toString
