module

public import Class.Analysis.SpecialFunctions.Exponential
public import Class.Analysis.SpecialFunctions.logarithm

@[expose] public section

/-- `v.exp = (fun b => (v b).exp)`, entrywise (py `Exp(v)`). -/
noncomputable def Function.exp {α β : Type*} [Exp β] (v : α → β) : α → β :=
  fun b => Exp.exp (v b)

/-- `v.log = (fun b => (v b).log)`, entrywise (py `Log(v)`). -/
noncomputable def Function.log {α β : Type*} [Log β] (v : α → β) : α → β :=
  fun b => Log.log (v b)
