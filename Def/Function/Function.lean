module
public import Class.Analysis.SpecialFunctions.logarithm
public import Def.Function.Type
public import Def.Data.Vector.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Instance.HMul.FunctionFin.FunctionFin.FunctionFinMax
public import Instance.HAdd.FunctionFin.Type.FunctionFin
public import Instance.HSub.FunctionFin.Type.FunctionFin
public import Instance.HDiv.Function.Type.Function
public import Instance.HMul.FunctionFin.Type.FunctionFin
public import Instance.HMul.Type.FunctionFin.FunctionFin
public import Instance.HPow.FunctionFin.FunctionFin.FunctionFin
public import Instance.LE.FunctionFin
public import Instance.LT.FunctionFin
public import Instance.Data.Fin.Exp
@[expose] public section


/-- `v.exp = (fun b => (v b).exp)`, entrywise (py `Exp(v)`). -/
noncomputable def Function.exp {α β : Type*} [Exp β] (v : α → β) : α → β :=
  fun b => Exp.exp (v b)

/-- `v.log = (fun b => (v b).log)`, entrywise (py `Log(v)`). -/
noncomputable def Function.log {α β : Type*} [Log β] (v : α → β) : α → β :=
  fun b => Log.log (v b)

/-- Normalize the exponentials of a finitely indexed function by their sum. -/
@[reducible]
noncomputable def Function.softmax {ι : Type*} [Fintype ι] [Exp α] (x : ι → α) : ι → α :=
  Exp.exp x / (Exp.exp x).sum
