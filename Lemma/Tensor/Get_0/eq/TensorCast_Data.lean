import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.DataGet.eq.GetUnflattenData
open Bool Tensor Vector


@[path]
private lemma main
-- given
  (X : Tensor α (1 :: s)) :
-- imply
  X.get (0 : Fin 1) = ⟨cast (congrArg (List.Vector α) (by simp)) X.data⟩ := by
-- proof
  apply Eq.of.EqDataS
  simp
  apply Eq_Cast.of.SEq
  rw [DataGet.eq.GetUnflattenData.fin]
  apply SEq.of.All_EqGetS.Eq.fin
  .
    intro t
    erw [GetUnflatten.eq.Get_AddMul.fin]
    simp
  .
    simp

@[path]
private lemma ndarray
-- given
  (X : NDArray α (1 :: s)) :
-- imply
  X.get (0 : Fin 1) =
    ⟨cast (congrArg (fun n => Fin n → α) (by simp)) X.data⟩ := by
-- proof
  apply ndarray_data_injective
  funext i
  simp only [NDArray.get, NDArray.toVector, List.tail_cons, List.prod_cons, Fin.val_zero,
    Nat.zero_mul, Nat.zero_add]
  have hi : (⟨i.val, by simpa using i.isLt⟩ : Fin (1 :: s).prod) =
      Fin.cast (by simp) i := by
    apply Fin.ext
    rfl
  have hdata := congrArg X.data hi
  have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (j : Fin m),
      cast (congrArg (fun n => Fin n → α) h) v j = v[Fin.cast h.symm j] := by
    intro n m h
    subst h
    intro v j
    rfl
  exact hdata.trans (hcast (by simp) X.data i).symm


-- created on 2026-01-10
-- updated on 2027-01-01
