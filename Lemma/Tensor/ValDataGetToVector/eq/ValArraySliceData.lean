import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.HEq.SEq
import Lemma.Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
open Vector Bool Nat


@[path]
private lemma main
-- given
  (a : Tensor α (s₀ :: s))
  (i : Fin s₀) :
-- imply
  a.toVector[i].data.val = (a.data.array_slice (i * s.prod) s.prod).val := by
-- proof
  simp [Tensor.toVector]
  congr
  ·
    funext a
    rw [EqMin_SubMulS]
  ·
    have := GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (n := ((s₀ :: s).take 1).prod) (n' := (s₀ :: s).headD 1) (i := i)
      (by simp)
      (by simp)
      (List.Vector.splitAt a.data 1)
      (fun data ↦ (⟨data⟩ : Tensor α s))
    simp at this
    simp [GetElem.getElem]
    erw [this]
    apply HEq.SEq
    apply GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
    repeat grind

@[path]
private lemma ndarray
-- given
  (a : NDArray α (s₀ :: s))
  (i : Fin s₀) :
-- imply
  Function.SEq (a.toVector i).data
    (Function.array_slice a.data (i * s.prod) s.prod) := by
-- proof
  have hi : (i : ℕ) < s₀ := i.isLt
  have hp : (s₀ :: s).prod = s₀ * s.prod := by simp
  have hlen : s.prod ⊓ ((s₀ :: s).prod - i * s.prod) = s.prod := by
    rw [Nat.min_eq_left]
    rw [hp]
    exact Nat.le_sub_of_add_le (by nlinarith [Nat.mul_le_mul_right s.prod (Nat.succ_le_of_lt hi)])
  have hdata : (a.toVector i).data =
      cast (congrArg (fun n => Fin n → α) hlen)
        (Function.array_slice a.data (i * s.prod) s.prod) := by
    funext (j : Fin s.prod)
    change a.data ⟨i.val * s.prod + j.val, _⟩ =
      cast (congrArg (fun n => Fin n → α) hlen)
        (Function.array_slice a.data (i.val * s.prod) s.prod) j
    have hcast : ∀ {n m : ℕ} (h : n = m) (v : Fin n → α) (j : Fin m),
        cast (congrArg (fun n => Fin n → α) h) v j = v[Fin.cast h.symm j] := by
      intro n m h
      subst h
      intro v j
      rfl
    rw [hcast hlen]
    simp
    congr 1
  exact ⟨by simpa using hlen.symm, hdata ▸ cast_heq _ _⟩


-- created on 2025-05-18
-- updated on 2026-12-14
