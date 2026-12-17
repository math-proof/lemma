module
public import Def.Lean.ConstantInfo
public import Def.AxiomVal.String
public import Def.DefinitionVal.String
public import Def.TheoremVal.String
public import Def.OpaqueVal.String
public import Def.QuotVal.String
public import Def.InductiveVal.String
public import Def.RecursorVal.String
@[expose] public section


def Lean.ConstantInfo.toString : Lean.ConstantInfo → String
  | .axiomInfo    val => val.toString
  | .defnInfo     val => val.toString
  | .thmInfo      val => val.toString
  | .opaqueInfo   val => val.toString
  | .quotInfo     val => val.toString
  | .inductInfo   val => val.toString
  | .ctorInfo     val => val.toString
  | .recInfo      val => val.toString
