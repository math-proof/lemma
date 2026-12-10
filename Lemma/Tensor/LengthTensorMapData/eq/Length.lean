import Def.Data.Tensor.Defs


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (f : α → α):
-- imply
  (⟨X.data.map f⟩ : Tensor α s).length = X.length := by
-- proof
  cases s <;>
  ·
    simp [Tensor.length]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (f : α → α) :
-- imply
  (⟨fun i => f (X.data i)⟩ : NDArray α s).length = X.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-10
