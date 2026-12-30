import Lemma.Tensor.GetMul.eq.MulGetS
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Def.FunctionFin_Tensor.Tensor_Cons
open Fin Nat Tensor Vector


@[path]
private lemma scalar
  [Mul α]
-- given
  (X : Tensor α (n :: s))
  (a : α) :
-- imply
  ([i < n] X[i]) * a = [i < n] X[i] * a := by
-- proof
  unfold Stack Tensor.OfVector
  simp only [HMul.hMul]
  apply Eq.of.EqDataS
  simp
  ext t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]

@[path]
private lemma ndarray_scalar
  [Mul α]
-- given
  (X : NDArray α (n :: s))
  (a : α) :
-- imply
  NDArray.Stack n (fun i => X[i]) * a = [i : n] X[i] * a := by
-- proof
  rfl

@[path]
private lemma main
  [Mul α]
-- given
  (g : Tensor α (n :: s))
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i) * g = [i < n] (f i * id (α := Tensor α s) g[i]) := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  rw [@Tensor.GetMul.eq.MulGetS]
  rw [EqGetStack.fun]
  rw [EqGetStack (f := fun j : Fin n => f ↑j * id (α := Tensor α s) g[j])]
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (g : NDArray α (n :: s))
  (f : ℕ → NDArray α s) :
-- imply
  NDArray.Stack n (fun i => f i) * g = [i : n] (f i * id (α := NDArray α s) g[i]) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  rw [@Tensor.GetMul.eq.MulGetS.ndarray]
  erw [EqGetStack.ndarray (f := fun j : Fin n => f ↑j * id (α := NDArray α s) g[j])]
  rw [EqGetStack.ndarray_fun]
  rfl

@[path]
private lemma fin
  [Mul α]
-- given
  (g : Tensor α (n :: s))
  (f : Fin n → Tensor α s) :
-- imply
  ([i < n] f[i]) * g = [i < n] (f[i] * id (α := Tensor α s) g[i]) := by
-- proof
  if h : n = 0 then
    subst h
    apply Eq.of.All_EqGetS.fin
    intro t
    have h_t := t.isLt
    simp at h_t
  else
    have := main g (fun i => if h_i : i < n then
      f ⟨i, by grind⟩
    else
      f ⟨0, by grind⟩)
    simp at this
    exact this

@[path]
private lemma ndarray_fin
  [Mul α]
-- given
  (g : NDArray α (n :: s))
  (f : Fin n → NDArray α s) :
-- imply
  NDArray.Stack n (fun i => f[i]) * g = [i : n] (f[i] * id (α := NDArray α s) g[i]) := by
-- proof
  if h : n = 0 then
    subst h
    apply Eq.of.All_EqGetS.ndarray
    intro t
    have h_t := t.isLt
    simp at h_t
  else
    have := ndarray g (fun i => if h_i : i < n then
      f ⟨i, by grind⟩
    else
      f ⟨0, by grind⟩)
    simp at this
    exact this


-- created on 2025-12-06
-- updated on 2026-12-21
