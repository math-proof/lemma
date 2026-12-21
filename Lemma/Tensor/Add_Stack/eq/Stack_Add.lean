import Lemma.Tensor.GetAdd.eq.AddGetS
open Tensor


@[path]
private lemma main
  [Add α]
-- given
  (g : Tensor α (m :: s))
  (f : ℕ → Tensor α s) :
-- imply
  g + [i < m] f i = [i < m] (id (α := Tensor α s) g[i] + f i) := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  rw [EqGetStack (fun k : Fin m => id (α := Tensor α s) g[k] + f k)]
  rw [GetAdd.eq.AddGetS]
  rw [EqGetStack.fun]
  rfl

@[path]
private lemma ndarray
  [Add α]
-- given
  (g : NDArray α (m :: s))
  (f : ℕ → NDArray α s) :
-- imply
  g + [i : m] f i = [i : m] (id (α := NDArray α s) g[i] + f i) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  rw [GetAdd.eq.AddGetS.ndarray]
  rw [EqGetStack.ndarray_fun]
  exact (EqGetStack.ndarray (fun k : Fin m => id (α := NDArray α s) g[k] + f k) i).symm


-- created on 2018-04-04
-- updated on 2026-12-21
