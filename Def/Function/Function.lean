module
public import Class.Analysis.SpecialFunctions.logarithm
public import Def.Function.Type
public import Instance.Data.Fin.Arithmetic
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
