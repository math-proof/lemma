import Lemma.Real.All_Any_All_LtAbsSub.of.EqLim
open Real


@[path]
private lemma main
  [LinearOrder α]
  [Zero α]
  [One α]
  [NoMaxOrder α]
  [ZeroLEOneClass α]
  [NeZero (1 : α)]
-- given
  (f : α → ℝ)
  (A : ℝ)
  (h : lim[x → ∞] f x = A) :
-- imply
  ∀ ε > 0, ∃ N > 0, ∀ x > N, |f x - A| < ε := by
-- proof
  apply All_Any_All_LtAbsSub.of.EqLim f A h


-- created on 2020-04-08
-- updated on 2026-12-27
