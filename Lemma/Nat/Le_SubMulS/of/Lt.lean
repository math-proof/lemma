module
public import Lemma.Nat.AddMul.le.Mul.of.Lt
public import Lemma.Nat.Le_Sub.of.LeAdd
public import Lemma.Nat.Add
open Nat


@[path]
private lemma left
  {n : ℕ}
-- given
  (h : i < n)
  (m : ℕ) :
-- imply
  m ≤ m * n - m * i := by
-- proof
  have h := AddMul.le.Mul.of.Lt h m
  apply Le_Sub.of.LeAdd
  rwa [Add.comm]

@[path]
private lemma main
  {n : ℕ}
-- given
  (h : i < n)
  (m : ℕ) :
-- imply
  m ≤ n * m - i * m := by
-- proof
  rw [mul_comm]
  rw [mul_comm (a := i)]
  apply left h


-- created on 2025-05-31
-- updated on 2026-12-10
