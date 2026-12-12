import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Map₂.eq.Map.of.Eq_1
import Instance.Data.Tensor.Defs.Part2
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Add)
- [comm](?lemma=Tensor.Add.comm)
-/
@[path, comm]
private lemma main
  [Add α]
-- given
  (X Y : Tensor α []) :
-- imply
  X + Y = Add.add X Y := by
-- proof
  apply Eq.of.EqDataS
  simp [HAdd.hAdd, Add.add]
  erw [Map₂.eq.Map.of.Eq_1 (n := [].prod) (by rfl)]
  rfl

@[path, comm]
private lemma ndarray
  [Add α]
-- given
  (X Y : NDArray α []) :
-- imply
  X + Y = Add.add X Y := by
-- proof
  rfl


-- created on 2026-09-02
-- updated on 2026-12-11
