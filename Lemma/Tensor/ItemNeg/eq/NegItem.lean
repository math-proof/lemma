import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Tensor.Type
import Lemma.Tensor.DataNeg.eq.NegData
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.ItemNeg.eq.NegItem)
- [comm](?lemma=Tensor.NegItem.eq.ItemNeg)
-/
@[path, comm]
private lemma main
  [Neg α]
-- given
  (a : Tensor α []) :
-- imply
  (-a).item = -a.item := by
-- proof
  unfold Tensor.item
  rw [DataNeg.eq.NegData]
  exact GetNeg.eq.NegGet.fin a.data ⟨0, Nat.zero_lt_one⟩

@[path, comm]
private lemma ndarray
  [Neg α]
-- given
  (a : NDArray α []) :
-- imply
  (-a).item = -a.item := by
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-09
