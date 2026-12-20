import Lemma.Tensor.EqTFnS.of.Eq.GtLength
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_dim : s.length > dim)
  (h : A ≃ B)
  (k : ℤ) :
-- imply
  A.permute ⟨dim, h_dim⟩ k ≃ B.permute ⟨dim, by rwa [← h.left]⟩ k := by
-- proof
  apply EqTFnS.of.Eq.GtLength h_dim h (fun (s : List ℕ) (dim : Fin s.length) (X : Tensor α s) => X.permute dim k)

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_dim : s.length > dim)
  (h : A ≃ B)
  (k : ℤ) :
-- imply
  A.permute ⟨dim, h_dim⟩ k ≃ B.permute ⟨dim, by rwa [← h.left]⟩ k := by
-- proof
  apply EqTFnS.of.Eq.GtLength.ndarray h_dim h (fun (s : List ℕ) (dim : Fin s.length) (X : NDArray α s) => X.permute dim k)


-- created on 2025-07-13
-- updated on 2026-12-20
