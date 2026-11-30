import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [One α]
-- given
  (s : List ℕ) :
-- imply
  (1 : Tensor α s).data = 1 :=
-- proof
  rfl

@[path]
private lemma ndarray
  [One α]
-- given
  (s : List ℕ) :
-- imply
  (1 : NDArray α s).data = 1 :=
-- proof
  rfl


-- created on 2025-10-12
-- updated on 2026-11-30
