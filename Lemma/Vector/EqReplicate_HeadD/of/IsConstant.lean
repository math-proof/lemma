import Instance.Data.Vector.Basic
import Instance.Data.Fin.Constant
import Def.Data.Vector.Basic
import Lemma.Vector.Eq.of.Val
import Lemma.List.EqReplicate_HeadD.of.IsConstant
import Theorem.Data.Vector.Basic
open Vector List


/--
attribute generated:
- [path](?lemma=Vector.EqReplicate_HeadD.of.IsConstant)
- [comm](?lemma=Vector.EqReplicate_HeadD.of.IsConstant)
-/
@[path, comm]
private lemma main
  {s : List.Vector α n}
-- given
  (h : s is constant)
  (default : α) :
-- imply
  List.Vector.replicate n (s.headD default) = s := by
-- proof
  have h := EqReplicate_HeadD.of.IsConstant h
  have h := h default
  have h_eq_length : s.val.length = s.length := by simp [List.Vector.length]
  have h_eq_headD : s.val.headD default = s.headD default := rfl
  rw [h_eq_length, h_eq_headD] at h
  let vec : List.Vector α n := ⟨
    List.replicate s.length (s.headD default),
    by simp
  ⟩
  have h_eq_vector : List.Vector.replicate s.length (s.headD default) = vec := rfl
  let vec' : List.Vector α n := ⟨
    s.val,
    h_eq_length
  ⟩
  have h_eq_vec : vec.val = vec'.val := by
    rw [← h]
  have h_eq_vec : vec = vec' := Eq.of.Val h_eq_vec
  have h_eq_s : s = vec' := rfl
  rw [h_eq_vector, h_eq_vec, h_eq_s]

@[path, comm]
private lemma Fun
  {s : Fin n → α}
-- given
  (h : s is constant)
  (default : α) :
-- imply
  Function.replicate n (s.headD default) = s := by
-- proof
  funext i
  simp only [Function.replicate, Function.headD]
  split_ifs with h0
  · exact h ⟨0, h0⟩ i
  · exfalso
    exact h0 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)


-- created on 2025-10-03
-- updated on 2026-11-29
