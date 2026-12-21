import Lemma.Tensor.GetMul.eq.MulGetS
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (g : Tensor α (n :: s))
  (f : ℕ → Tensor α s) :
-- imply
  g * [i < n] f i = [i < n] (id (α := Tensor α s) g[i] * f i) := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  rw [EqGetStack (fun k : Fin n => id (α := Tensor α s) g[k] * f k)]
  rw [GetMul.eq.MulGetS]
  rw [EqGetStack.fun]
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (g : NDArray α (n :: s))
  (f : ℕ → NDArray α s) :
-- imply
  g * [i : n] f i = [i : n] (id (α := NDArray α s) g[i] * f i) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  rw [GetMul.eq.MulGetS.ndarray]
  rw [EqGetStack.ndarray_fun]
  exact (EqGetStack.ndarray (fun k : Fin n => id (α := NDArray α s) g[k] * f k) i).symm

@[path]
private lemma fin
  [Mul α]
-- given
  (g : Tensor α (n :: s))
  (f : Fin n → Tensor α s) :
-- imply
  g * [i < n] f[i] = [i < n] (id (α := Tensor α s) g[i] * f[i]) := by
-- proof
  if h : n = 0 then
    subst h
    apply Eq.of.All_EqGetS.fin
    intro t
    have h_t := t.isLt
    simp at h_t
  else
    have := main g (fun i => if h_i : i < n then f ⟨i, by grind⟩ else f ⟨0, by grind⟩)
    simp at this
    exact this

@[path]
private lemma ndarray_fin
  [Mul α]
-- given
  (g : NDArray α (n :: s))
  (f : Fin n → NDArray α s) :
-- imply
  g * [i : n] f[i] = [i : n] (id (α := NDArray α s) g[i] * f[i]) := by
-- proof
  if h : n = 0 then
    subst h
    apply Eq.of.All_EqGetS.ndarray
    intro t
    have h_t := t.isLt
    simp at h_t
  else
    have := ndarray g (fun i => if h_i : i < n then f ⟨i, by grind⟩ else f ⟨0, by grind⟩)
    simp at this
    exact this


-- created on 2021-11-25
-- updated on 2026-12-21
