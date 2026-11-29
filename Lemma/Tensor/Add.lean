import Lemma.Tensor.Eq.is.EqDataS
import Def.Data.Tensor.Prod
import Lemma.Vector.Map₂.eq.Map.of.Eq_1
import Instance.Data.Tensor.Defs.Part2
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Add)
- [comm](?lemma=Tensor.Add)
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


-- created on 2026-09-02
-- updated on 2026-11-20
