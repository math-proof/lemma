import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetDiv.eq.DivGetS
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Def.FunctionFin_Tensor.Tensor_Cons
open Fin Nat Tensor Vector


@[path]
private lemma scalar
  [Div α]
-- given
  (X : Tensor α (n :: s))
  (a : α) :
-- imply
  ([i < n] X[i]) / a = [i < n] X[i] / a := by
-- proof
  unfold Stack Tensor.OfVector
  simp only [HDiv.hDiv]
  apply Eq.of.EqDataS
  simp
  ext t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]

@[path]
private lemma ndarray_scalar
  [Div α]
-- given
  (X : NDArray α (n :: s))
  (a : α) :
-- imply
  NDArray.Stack n (fun i => X[i]) / a = [i : n] X[i] / a :=
-- proof
  rfl

@[path]
private lemma main
  [Div α]
-- given
  (g : Tensor α (n :: s))
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i) / g = [i < n] (f i / id (α := Tensor α s) g[i]) := by
-- proof
  simp
  apply Eq.of.All_EqGetS
  intro i
  let F (j : Fin n) : Tensor α s := f j / id (α := Tensor α s) g[j]
  change (([i < n] f i) / g)[i] = (Stack n F)[i]
  erw [Tensor.EqGetStack (f := F) i]
  erw [Tensor.GetDiv.eq.DivGetS]
  erw [EqGetStack.fun f i]
  rfl

@[path]
private lemma ndarray
  [Div α]
-- given
  (g : NDArray α (n :: s))
  (f : ℕ → NDArray α s) :
-- imply
  NDArray.Stack n (fun i : Fin n => f i) / g =
    [i : n] (f i / id (α := NDArray α s) g[i]) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  let F (j : Fin n) : NDArray α s := f j / id (α := NDArray α s) g[j]
  change (NDArray.Stack n (fun i : Fin n => f i) / g)[i] = (NDArray.Stack n F)[i]
  erw [EqGetStack.ndarray (f := F) i]
  erw [Tensor.GetDiv.eq.DivGetS.ndarray]
  erw [EqGetStack.ndarray_fun f i]
  rfl

@[path]
private lemma fin
  [Div α]
-- given
  (g : Tensor α (n :: s))
  (f : Fin n → Tensor α s) :
-- imply
  ([i < n] f[i]) / g = [i < n] (f[i] / id (α := Tensor α s) g[i]) := by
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
    simpa using this

@[path]
private lemma ndarray_fin
  [Div α]
-- given
  (g : NDArray α (n :: s))
  (f : Fin n → NDArray α s) :
-- imply
  NDArray.Stack n f / g = [i : n] (f[i] / id (α := NDArray α s) g[i]) := by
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
    simpa using this


-- created on 2026-08-15
-- updated on 2026-12-20
