import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Instance.LinearAlgebra.Matrix.Order
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Matrix.Basic


/--
The band of the all-ones matrix is entrywise nonnegative:

\[
(\mathbf{1}_{n\times n})_{\mathrm{band\_part}(l,u)} \ge 0.
\]
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
-- given
  (n l u : ℕ) :
-- imply
  (Matrix.of fun (_ : Fin n) (_ : Fin n) => (1 : α)).band_part l u ≥ 0 := by
-- proof
  intro i j
  simp only [Matrix.band_part, Matrix.of_apply]
  split_ifs
  ·
    exact zero_le_one
  ·
    exact le_rfl


-- created on 2026-11-29
