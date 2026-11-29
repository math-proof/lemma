import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Defs
open Matrix Set
open scoped Matrix


/--
The undilated band of the all-ones matrix keeps exactly the entries whose column offset lies in
\([-l, u]\):

\[
(\mathbf{1}_{m \times n})_{\mathrm{band\_part}(l,u)}(i,j)
=\begin{cases}1, & -l \le j - i \le u,\\ 0, & \text{otherwise.}\end{cases}
\]
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
-- given
  (m n l u : ℕ) :
-- imply
  (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : α)).band_part l u =
    [i < m][j < n] (if (j - i : ℤ) ∈ Icc (-(l : ℤ)) u then (1 : α) else 0) := by
-- proof
  ext i j
  simp [Matrix.band_part, Matrix.of_apply]


-- created on 2026-11-29
