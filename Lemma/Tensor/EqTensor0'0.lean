import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (⟨(0 : List.Vector α s.prod)⟩ : Tensor α s) = 0 :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (⟨(0 : Fin s.prod → α)⟩ : NDArray α s) = 0 :=
-- proof
  rfl


-- created on 2025-11-30
-- updated on 2026-12-03
