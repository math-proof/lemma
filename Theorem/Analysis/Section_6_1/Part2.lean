module
public import Mathlib
public import Theorem.Analysis.Section_5_1.Part9
public import Theorem.Analysis.Section_5_3.Part12
public import Theorem.Analysis.Section_5_epilogue.Part5
public import Instance.Analysis.Section_6_1
public import Abbrev.Sequence.Sequence.FunctionNatReal
public import Instance.Coe.FunctionNatReal.Sequence
public import Abbrev.Sequence.Sequence.FunctionBraceGeFDiv.Int


public section

namespace Chapter6

lemma Sequence.eval_mk {n m:ℤ} (a: { n // n ≥ m } → ℝ) (h: n ≥ m) :
    (Sequence.mk' m a) n = a ⟨ n, h ⟩ := by simp [h]

@[simp]
lemma Sequence.eval_coe (n:ℕ) (a: ℕ → ℝ) : (a:Sequence) n = a n := by simp

end Chapter6
