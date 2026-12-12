import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Instance.Analysis.Real.Relational
import Instance.Data.Tensor.Defs.Part3
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Eq0Coe0)
- [comm](?lemma=Tensor.Eq_0Coe0)
-/
@[path, comm]
private lemma main
-- given
  (s : List ℕ) :
-- imply
  (0 : Tensor ℝ* s) = (0 : Tensor ℝ s) := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.map]
  simp [EqData0'0]
  ext i
  simp [EqGet0_0.fin]

@[path, comm]
private lemma ndarray
-- given
  (s : List ℕ) :
-- imply
  (0 : NDArray ℝ* s) = (0 : NDArray ℝ s) := by
-- proof
  change (⟨fun _ => (0 : ℝ*)⟩ : NDArray ℝ* s) = (⟨fun _ => (0 : ℝ)⟩ : NDArray ℝ s)
  congr 1


-- created on 2026-07-29
-- updated on 2026-12-12
