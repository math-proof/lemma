import Lemma.Tensor.EqTFnS.of.Eq.GtLength
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_d : s.length > d)
  (h : A ≃ B)
  (n : ℕ) :
-- imply
  A.repeat ⟨d, h_d⟩ n ≃ B.repeat ⟨d, by rwa [← h.left]⟩ n := by
-- proof
  apply EqTFnS.of.Eq.GtLength h_d h (fun (s : List ℕ) (d : Fin s.length) (X : Tensor α s) => X.repeat d n)

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_d : s.length > d)
  (h : A ≃ B)
  (n : ℕ) :
-- imply
  A.repeat ⟨d, h_d⟩ n ≃ B.repeat ⟨d, by rwa [← h.left]⟩ n := by
-- proof
  apply EqTFnS.of.Eq.GtLength.ndarray h_d h (fun (s : List ℕ) (d : Fin s.length) (X : NDArray α s) => X.repeat d n)


-- created on 2025-07-13
-- updated on 2026-12-20
