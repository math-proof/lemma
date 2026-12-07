module
public import Lemma.Int.EqToNat
public import Lemma.Nat.CoeMul.eq.MulCoeS
public import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
public import Lemma.Rat.EqToNatCeilDivSubMul.of.Lt
open Int Nat Rat


@[path]
private lemma main
-- given
  (i : Fin n)
  (m : ℕ) :
-- imply
  (⟨i, m * n, n⟩ : Slice).length (m * n) = m := by
-- proof
  unfold Slice.length
  simp [EqAdd_Mul_DivSub1Sign_2]
  repeat rw [MulCoeS.eq.CoeMul]
  rw [EqAdd_Mul_DivSub1Sign_2]
  rw [EqToNat]
  simp
  rw [EqToNatCeilDivSubMul.of.Lt]
  simp

@[path]
private lemma Comm
-- given
  (i : Fin n)
  (m : ℕ) :
-- imply
  (⟨i, n * m, n⟩ : Slice).length (n * m) = m := by
-- proof
  have := main i m
  rwa [mul_comm m n, mul_comm] at this


-- created on 2025-11-14
-- updated on 2026-12-07
