import Lemma.Tensor.DataDiv.eq.DivDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Div.eq.Div_Replicate
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Div.eq.Div_TensorReplicate)
- [comm](?lemma=Tensor.Div_TensorReplicate.eq.Div)
-/
@[path, comm]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  X / a = X / ⟨List.Vector.replicate s.prod a⟩ := by
-- proof
  apply Eq.of.EqDataS
  change X.data / a = (X / ⟨List.Vector.replicate s.prod a⟩).data
  rw [DataDiv.eq.DivDataS]
  simp
  apply Div.eq.Div_Replicate

@[path, comm]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  X / a = X / (⟨Function.replicate s.prod a⟩ : NDArray α s) := by
-- proof
  change (⟨X.data / a⟩ : NDArray α s) =
    ⟨X.data / Function.replicate s.prod a⟩
  rfl


-- created on 2026-08-15
-- updated on 2026-12-12
