module
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
@[expose] public section


noncomputable def FunctionalAnalysis.RieszThorinWanted.ph {α : Type*} (h : α → Complex) (i : α) : Complex :=
  if h i = 0 then 0 else h i / (‖h i‖ : ℂ)
