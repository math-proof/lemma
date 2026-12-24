import Lemma.Tensor.SEqResize_0.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0)
- [cast](?lemma=Tensor.Resize_0.eq.Cast.of.Eq_Get_0.GtLength_0)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_n : n = s[0])
  (X : Tensor α s) :
-- imply
  X.resize ⟨0, by grind⟩ n ≃ X := by
-- proof
  subst h_n
  apply SEqResize_0.of.GtLength_0 h_s

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_n : n = s[0])
  (X : NDArray α s) :
-- imply
  X.resize ⟨0, by grind⟩ n ≃ X := by
-- proof
  subst h_n
  apply SEqResize_0.of.GtLength_0.ndarray h_s


-- created on 2026-07-09
-- updated on 2026-12-24
