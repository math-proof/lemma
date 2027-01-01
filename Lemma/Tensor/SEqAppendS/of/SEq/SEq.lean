import Lemma.Bool.SEq.is.Eq
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
open Bool


@[path]
private lemma main
  {A : Tensor α (n :: s)}
  {B : Tensor α (m :: s')}
  {A' : Tensor α (n' :: s)}
  {B' : Tensor α (m' :: s')}
-- given
  (h : A ≃ B)
  (h' : A' ≃ B') :
-- imply
  Tensor.vstack A A' ≃ Tensor.vstack B B' := by
-- proof
  have h_s := h.left
  have h_s' := h'.left
  injection h_s with h_n h_s_eq
  injection h_s' with h_n' h_s_eq
  subst h_n h_n' h_s_eq
  have h := Eq.of.SEq h
  have h' := Eq.of.SEq h'
  rw [h, h']

@[path]
private lemma ndarray
  {A : NDArray α (n :: s)}
  {B : NDArray α (m :: s')}
  {A' : NDArray α (n' :: s)}
  {B' : NDArray α (m' :: s')}
-- given
  (h : SEq (Vector := fun k => Fin k → α) A.data B.data)
  (h' : SEq (Vector := fun k => Fin k → α) A'.data B'.data) :
-- imply
  SEq (Vector := fun k => Fin k → α) (NDArray.vstack A A').data
    (NDArray.vstack B B').data := by
-- proof
  have h_s := h.left
  have h_s' := h'.left
  simp only [List.prod_cons] at h_s h_s'
  have h_out : ((n + n') :: s).prod = ((m + m') :: s').prod := by
    simp only [List.prod_cons]
    rw [Nat.right_distrib, Nat.right_distrib, h_s, h_s']
  refine ⟨h_out, ?_⟩
  have h_append {a b c d : ℕ} (h_ab : a = b) (h_cd : c = d)
    {u : Fin a → α} {v : Fin b → α} {w : Fin c → α} {z : Fin d → α}
    (hu : u ≍ v) (hw : w ≍ z) :
    Fin.append u w ≍ Fin.append v z := by
    cases h_ab
    cases h_cd
    rw [eq_of_heq hu, eq_of_heq hw]
  have h_raw := h_append h_s h_s' h.right h'.right
  have h_cast {m n : ℕ} (h : m = n) (v : Fin m → α) :
    cast (congrArg (fun k => Fin k → α) h) v ≍ v := by
    cases h
    rfl
  have h_A_len : n * s.prod + n' * s.prod = (n + n') * s.prod := by
    rw [Nat.right_distrib]
  have h_B_len : m * s'.prod + m' * s'.prod = (m + m') * s'.prod := by
    rw [Nat.right_distrib]
  have h_cast_A := h_cast h_A_len (Fin.append A.data A'.data)
  have h_cast_B := h_cast h_B_len (Fin.append B.data B'.data)
  simpa only [NDArray.vstack, List.prod_cons] using
    h_cast_A.trans (h_raw.trans h_cast_B.symm)


-- created on 2026-01-13
-- updated on 2026-12-11
