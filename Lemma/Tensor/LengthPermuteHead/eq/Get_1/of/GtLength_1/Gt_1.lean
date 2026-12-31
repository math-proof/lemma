import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
open List Tensor


@[path]
private lemma main
-- given
  (h_d : d > 1)
  (h : s.length > 1)
  (X : Tensor α s) :
-- imply
  (X.permuteHead d).length = s[1] := by
-- proof
  have h_min := lt_min h_d h
  have h_take : 1 < (s.take d).length := by simpa using h_min
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    rw [List.getElem_append_left (by simpa using Nat.zero_lt_of_lt h_take), List.getElem_rotate]
    simp [Nat.mod_eq_of_lt h_min]
  ·
    simp
    omega

@[path]
private lemma ndarray
-- given
  (h_d : d > 1)
  (h : s.length > 1)
  (X : NDArray α s) :
-- imply
  (X.permuteHead d).length = s[1] := by
-- proof
  have h_min := lt_min h_d h
  have h_take : 1 < (s.take d).length := by simpa using h_min
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    rw [List.getElem_append_left (by simpa using Nat.zero_lt_of_lt h_take), List.getElem_rotate]
    simp [Nat.mod_eq_of_lt h_min]
  ·
    simp
    omega


-- created on 2025-11-03
-- updated on 2026-12-13
