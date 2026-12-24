import Lemma.Tensor.SEqResize.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SEqResize.of.Eq_Get)
- [comm](?lemma=Tensor.SEq_Resize.of.Eq_Get)
- [cast](?lemma=Tensor.Resize.eq.Cast.of.Eq_Get)
-/
@[path, comm, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (h_n : n = s[i])
  (X : Tensor α s) :
-- imply
  X.resize ⟨i, by grind⟩ n ≃ X := by
-- proof
  rw [h_n]
  exact SEqResize.of.GtLength_0 (by grind) X (i := i)

@[path, comm, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (h_n : n = s[i])
  (X : NDArray α s) :
-- imply
  X.resize ⟨i, by grind⟩ n ≃ X := by
-- proof
  rw [h_n]
  exact SEqResize.of.GtLength_0.ndarray (by grind) X (i := i)


-- created on 2026-07-10
-- updated on 2026-12-24
