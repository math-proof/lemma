import Lemma.Tensor.ReshapeBFn.eq.BFnReshape.of.Dvd
import Def.Data.Tensor.Unsqueeze
open Tensor


@[path]
private lemma main
-- given
  (f : α → α → α)
  (X : Tensor α s)
  (B : Tensor α [])
  (d : ℕ) :
-- imply
  (X.map (f · B.data[0])).unsqueeze d = (X.unsqueeze d).map (f · B.data[0]) := by
-- proof
  simp only [Tensor.unsqueeze]
  apply ReshapeBFn.eq.BFnReshape.of.Dvd

@[path]
private lemma ndarray
-- given
  (f : α → α → α)
  (X : NDArray α s)
  (B : NDArray α [])
  (d : ℕ) :
-- imply
  (X.map (f · (B.data ⟨0, by simp⟩))).unsqueeze d =
    (X.unsqueeze d).map (f · (B.data ⟨0, by simp⟩)) := by
-- proof
  simp only [NDArray.unsqueeze]
  apply ReshapeBFn.eq.BFnReshape.of.Dvd.ndarray


-- created on 2026-08-16
-- updated on 2026-12-15
