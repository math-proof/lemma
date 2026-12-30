import Lemma.Tensor.Stack.eq.AppendStackS
import Lemma.Tensor.Stack.of.All_Eq
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


@[path]
private lemma main
  {n m : ℕ}
-- given
  (f g : ℕ → Tensor α s) :
-- imply
  ([i < n + m] if (i : ℕ) < n then f i else g i) = Tensor.vstack ([i < n] f i) ([i < m] g (n + i)) := calc
-- proof
  _ = Tensor.vstack ([i < n] (if (i : ℕ) < n then f i else g i)) ([i < m] (if n + (i : ℕ) < n then f (n + i) else g (n + i))) :=
    Stack.eq.AppendStackS (n := n) (j := m) (fun i => if i < n then f i else g i)
  _ = Tensor.vstack ([i < n] f i) ([i < m] g (n + i)) := by
    apply congrArg₂ <;>
    ·
      apply Stack.of.All_Eq.fin
      grind

@[path]
private lemma ndarray
  {n m : ℕ}
-- given
  (f g : ℕ → NDArray α s) :
-- imply
  ([i : n + m] if (i : ℕ) < n then f i else g i) = NDArray.vstack ([i : n] f i) ([i : m] g (n + i)) := calc
-- proof
  _ = NDArray.vstack ([i : n] (if (i : ℕ) < n then f i else g i)) ([i : m] (if n + (i : ℕ) < n then f (n + i) else g (n + i))) :=
    Stack.eq.AppendStackS.ndarray (n := n) (j := m) (fun i => if i < n then f i else g i)
  _ = NDArray.vstack ([i : n] f i) ([i : m] g (n + i)) := by
    apply congrArg₂ <;>
    ·
      apply Stack.of.All_Eq.ndarray_fin
      grind


-- created on 2021-10-04
-- updated on 2026-12-24
