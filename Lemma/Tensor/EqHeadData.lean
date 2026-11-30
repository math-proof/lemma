import Instance.Data.Tensor.Defs.Part3
import Instance.Data.Tensor.Tensor


@[path]
private lemma main
-- given
  (x : α) :
-- imply
  (x : Tensor α []).data.head = x := by
-- proof
  rfl

@[path]
private lemma ndarray
-- given
  (x : α) :
-- imply
  (x : NDArray α []).data ⟨0, by simp⟩ = x := by
-- proof
  rfl

@[path]
private lemma nat
  [NatCast α]
-- given
  (x : ℕ) :
-- imply
  (x : Tensor α []).data.head = x := by
-- proof
  rfl

@[path]
private lemma ndarray_nat
  [NatCast α]
-- given
  (x : ℕ) :
-- imply
  (⟨fun _ => (x : α)⟩ : NDArray α []).data ⟨0, by simp⟩ = x := by
-- proof
  rfl


-- created on 2025-12-30
-- updated on 2026-11-30
