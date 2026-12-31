import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
open Tensor Bool


@[path]
private lemma main
  {v : List.Vector (Tensor α s) n}
  {v' : List.Vector (Tensor α s) n'}
-- given
  (h : v ≃ v') :
-- imply
  Tensor.OfVector v ≃ Tensor.OfVector v' := by
-- proof
  unfold Tensor.OfVector
  have h_n : n = n' := h.left
  apply SEq.of.SEqDataS.Eq (by simpa)
  simp
  subst h_n
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray
  {v v' : Fin n → NDArray α s}
-- given
  (h : ∀ i, v i ≃ v' i) :
-- imply
  NDArray.OfVector v ≃ NDArray.OfVector v' := by
-- proof
  apply SEq.of.SEqDataS.Eq.ndarray rfl
  constructor
  · rfl
  ·
    apply heq_of_eq
    funext k
    if hp : s.prod = 0 then
      exact Fin.elim0 (Fin.cast (by simp [hp, List.prod_cons]) k)
    else
      simp only [NDArray.OfVector]
      have hp0 : 0 < s.prod := Nat.pos_of_ne_zero hp
      have hkn : k.val < n * s.prod := by
        simpa only [List.prod_cons, Nat.mul_comm] using k.isLt
      have hi : k.val / s.prod < n := (Nat.div_lt_iff_lt_mul hp0).mpr hkn
      let i : Fin n := ⟨k.val / s.prod, hi⟩
      let j : Fin s.prod := ⟨k.val % s.prod, Nat.mod_lt _ hp0⟩
      change (v i).data j = (v' i).data j
      exact congrFun (eq_of_heq (SEqDataS.of.SEq.Eq.ndarray rfl (h i)).right) j


-- created on 2026-01-11
-- updated on 2026-12-17
