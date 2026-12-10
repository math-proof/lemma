import Def.Function.Type
import Lemma.Vector.GetDrop.eq.Get_Add.of.Lt_Sub
open Vector


@[path]
private lemma main
  [Add α] [Zero α]
  {s : List.Vector α n}
-- given
  (h : n > 0) :
-- imply
  s.sum = s[0] + (s.drop 1).sum := by
-- proof
  obtain ⟨_ | ⟨head, tail⟩, hs⟩ := s
  ·
    simp at hs
    apply (Nat.ne_of_gt h).elim
    omega
  · rfl

@[path]
private lemma Fun
  [AddCommMonoid α]
  {s : Fin n → α}
-- given
  (h : n > 0) :
-- imply
  s.sum = s[0] + (s.drop 1).sum := by
-- proof
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  symm
  have h := GetDrop.eq.Get_Add.of.Lt_Sub.fun (n := 1) (m := n' + 1) (j := i) i.isLt s
  simp only [GetElem.getElem] at h
  exact h.trans (congrArg s (Fin.ext (by simp [Nat.add_comm])))


-- created on 2026-07-11
-- updated on 2026-12-10
