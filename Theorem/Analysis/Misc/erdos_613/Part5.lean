module

public import Mathlib
public import Def.Analysis.Misc.erdos_613.Part7
public import Instance.DecidablePred.isA1
public import Instance.DecidablePred.isB1
public import Instance.DecidablePred.isA2
public import Instance.DecidablePred.isB2
public import Instance.DecidablePred.inBlock1
public import Instance.DecidablePred.inBlock2
open Classical
open scoped BigOperators


public section

namespace PikhurkoN5

open V

@[simp] lemma inBlock1_iff (v : V) : inBlock1 v ↔ (isA1 v ∨ isB1 v) := by
  cases v <;> simp [inBlock1, isA1, isB1]

@[simp] lemma inBlock2_iff (v : V) : inBlock2 v ↔ (isA2 v ∨ isB2 v) := by
  cases v <;> simp [inBlock2, isA2, isB2]

@[simp] lemma not_isA1_and_isB1 (v : V) : ¬ (isA1 v ∧ isB1 v) := by
  cases v <;> simp [isA1, isB1]

@[simp] lemma not_isA2_and_isB2 (v : V) : ¬ (isA2 v ∧ isB2 v) := by
  cases v <;> simp [isA2, isB2]

end PikhurkoN5
