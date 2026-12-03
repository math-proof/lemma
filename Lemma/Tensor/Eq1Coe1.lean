import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData1'1
import Lemma.List.EqGet__1
import Theorem.Analysis.Real.Relational
import Instance.Data.Tensor.Defs.Part3
open Tensor Vector List


/--
attribute generated:
- [path](?lemma=Tensor.Eq1Coe1)
- [comm](?lemma=Tensor.Eq_1Coe1)
-/
@[path, comm]
private lemma main
-- given
  (s : List ℕ) :
-- imply
  (1 : Tensor ℝ* s) = (1 : Tensor ℝ s) := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.map]
  simp [EqData1'1]
  ext i
  simp [List.EqGet__1.fin]


-- created on 2026-07-29
