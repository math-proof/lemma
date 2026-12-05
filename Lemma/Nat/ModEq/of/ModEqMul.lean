import Lemma.Nat.ModMod_Mul.eq.Mod
import Lemma.Nat.ModEq.is.Mod
import Instance.Data.Int.Integers
open Nat


@[path]
private lemma main
  {x y d n : ℕ}
-- given
  (h : x ≡ y [MOD d * n]) :
-- imply
  x ≡ y [MOD n] := by
-- proof
  rw [ModEq.is.Mod]
  rw [← ModMod_Mul.eq.Mod x d n, ← ModMod_Mul.eq.Mod y d n, Mod.of.ModEq h]

@[path]
private lemma left
  {x y d n : ℕ}
-- given
  (h : x ≡ y [MOD d * n]) :
-- imply
  x ≡ y [MOD d] := by
-- proof
  rw [ModEq.is.Mod]
  rw [← ModMod_Mul.eq.Mod x n d, ← ModMod_Mul.eq.Mod y n d]
  have h' : x % (n * d) = y % (n * d) := by
    rw [← mul_comm d n]
    exact Mod.of.ModEq h
  rw [← h']


-- created on 2026-08-03
-- updated on 2026-12-04
