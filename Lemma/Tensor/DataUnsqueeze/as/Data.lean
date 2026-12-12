import Lemma.Bool.SEqCast.of.Eq
import Lemma.Tensor.Unsqueeze.eq.TensorCast_Data
open Bool List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.DataUnsqueeze.as.Data)
- [cast](?lemma=Tensor.DataUnsqueeze.eq.Cast_Data)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.unsqueeze d).data ≃ X.data := by
-- proof
  rw [Unsqueeze.eq.TensorCast_Data]
  apply SEqCast.of.Eq
  apply (ProdInsertIdx.eq.Prod s d).symm

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  Function.SEq (X.unsqueeze d).data X.data := by
-- proof
  rw [Unsqueeze.eq.TensorCast_Data.ndarray]
  exact SEqCast.of.Eq (Vector := fun k => Fin k → α)
    (ProdInsertIdx.eq.Prod s d).symm X.data


-- created on 2025-11-30
-- updated on 2026-12-12
