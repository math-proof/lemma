import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData1'1
import Instance.Analysis.Real.Relational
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

@[path, comm]
private lemma ndarray
-- given
  (s : List ℕ) :
-- imply
  (1 : NDArray ℝ* s) = (1 : NDArray ℝ s) := by
-- proof
  change (⟨fun _ => (1 : ℝ*)⟩ : NDArray ℝ* s) = (⟨fun _ => (1 : ℝ)⟩ : NDArray ℝ s)
  congr 1


-- created on 2026-07-29
-- updated on 2026-12-12
