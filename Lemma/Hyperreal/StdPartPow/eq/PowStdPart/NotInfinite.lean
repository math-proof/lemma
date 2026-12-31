import Lemma.Hyperreal.EqSt
import Lemma.Hyperreal.Infinite.is.InfinitePow
import Lemma.Hyperreal.NotInfinite
import Lemma.Hyperreal.StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → ∞)
  (n : ℕ) :
-- imply
  stdPart (x ^ n) = stdPart x ^ n := by
-- proof
  induction n with
  | zero =>
    simp
  | succ n ih =>
    simp [pow_succ]
    rw [← ih]
    apply StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite _ h
    if h_n : n = 0 then
      subst h_n
      simp
    else
      have : NeZero n := ⟨h_n⟩
      rwa [InfinitePow.is.Infinite]


-- created on 2025-12-16
-- updated on 2026-10-26
