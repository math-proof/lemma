module

public import Class.Analysis.SpecialFunctions.logarithm

/-!
# Pointwise `Log` on `Fin n → α`

The function view of `Log (List.Vector α n)` (`Instance.Data.Vector.Functions`): the logarithm is
applied entrywise.
-/

@[expose] public section

/-- `log` of a function is the entrywise logarithm. -/
instance instLogFinFun {n : ℕ} {α : Type u} [Log α] : Log (Fin n → α) where
  log a := fun i => Log.log (a i)
  log_zero := by
    funext i
    exact Log.log_zero
  log_one := by
    funext i
    exact Log.log_one
  log_div_self x := by
    funext i
    exact Log.log_div_self (x i)
