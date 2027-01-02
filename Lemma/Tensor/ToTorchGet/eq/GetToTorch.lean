import Def.Tensor.Tensor
import Def.Tensor.Tensor_Tail.FinLength
open Tensor


/-- Selecting the leading index commutes with conversion to coordinate indexing. -/
@[path]
private lemma main
  {n : ℕ} {s : List ℕ}
  {X : NDArray α (n :: s)}
-- given
  (i : Fin n) :
-- imply
  ((X.get i).toTorch : Torch.Tensor α s) = X.toTorch.get i := by
-- proof
  apply congrArg Torch.Tensor.mk
  funext j
  apply congrArg X.data
  apply Fin.ext
  change i.val * s.prod + (s.equivFin j).val = (s.equivFin j).val + s.prod * i.val
  ring


-- created on 2027-01-02
