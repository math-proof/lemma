import Instance.Data.Tensor.Tensor


@[path]
private lemma main
  [NatCast α]
-- given
  (r : ℕ) :
-- imply
  (r : Tensor α s) = ⟨List.Vector.replicate s.prod (r : α)⟩ :=
-- proof
  rfl

@[path]
private lemma ndarray
  [NatCast α]
-- given
  (r : ℕ) :
-- imply
  (r : NDArray α s) = ⟨Function.replicate s.prod (r : α)⟩ :=
-- proof
  rfl


-- created on 2026-07-08
-- updated on 2026-12-05
