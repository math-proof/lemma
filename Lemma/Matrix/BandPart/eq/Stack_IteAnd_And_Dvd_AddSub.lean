import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/-- A dilated band retains exactly the entries within both diagonal bounds
whose offset from the lower boundary is divisible by the dilation. -/
@[path]
private lemma main
  [Zero α]
  {m n : ℕ}
-- given
  (X : α ^ (m × n))
  (l u d : ℕ) :
-- imply
  X.band_part l u d = ([i < m] [j < n]
    (if -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ u ∧ (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + l then X i j else 0)) := by
-- proof
  ext i j
  simp only [Matrix.band_part, Matrix.triu, Matrix.tril, Matrix.masked_fill,
    Matrix.of_apply, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | simp_all


-- created on 2026-12-25
-- updated on 2026-12-27
