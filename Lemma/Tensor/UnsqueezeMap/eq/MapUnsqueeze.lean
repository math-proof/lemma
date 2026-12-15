import Lemma.Tensor.ReshapeMap.eq.MapReshape.of.Dvd
import Def.Data.Tensor.Unsqueeze
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.UnsqueezeMap.eq.MapUnsqueeze)
- [comm](?lemma=Tensor.MapUnsqueeze.eq.UnsqueezeMap)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.map f).unsqueeze d = (X.unsqueeze d).map f := by
-- proof
  unfold Tensor.unsqueeze
  apply ReshapeMap.eq.MapReshape.of.Dvd

@[path, comm]
private lemma ndarray
  {f : α → β}
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (X.map f).unsqueeze d = (X.unsqueeze d).map f := by
-- proof
  unfold NDArray.unsqueeze
  apply ReshapeMap.eq.MapReshape.of.Dvd.ndarray


-- created on 2026-08-16
-- updated on 2026-12-15
