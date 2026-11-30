import Lemma.Hyperreal.InfiniteNeg.is.XEqExp_0
import Lemma.Hyperreal.InfinitePos.is.InfiniteNegSub
import Lemma.Hyperreal.InfinitePosInfty
open Hyperreal


/--
A real shifted by the infinite hyperreal `-∞` is infinitely negative, so its exponential is
infinitesimal:

\[
\exp\bigl(r + (-\infty)\bigr) \approx 0 .
\]
-/
@[path]
private lemma main
-- given
  (r : ℝ) :
-- imply
  Exp.exp ((r : ℝ*) + -∞) ≈ 0 := by
-- proof
  simpa [sub_eq_add_neg, Exp.exp] using
    XEqExp_0.of.InfiniteNeg (InfiniteNegSub.of.InfinitePos (x := ∞) r InfinitePosInfty)


-- created on 2026-11-30
