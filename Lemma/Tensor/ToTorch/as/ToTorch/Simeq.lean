import Def.Tensor.Tensor
import Notation.Logic.SEq
open Tensor


/-- Shape and heterogeneous equality are preserved by conversion to Torch coordinates. -/
@[path]
private lemma main
  {s t : List ℕ}
  {X : NDArray α s} {Y : NDArray α t}
-- given
  (h : X ≃ Y) :
-- imply
  (X.toTorch : Torch.Tensor α s) ≃ Y.toTorch := by
-- proof
  obtain ⟨rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  constructor <;> rfl


-- created on 2027-01-02
