import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Fourier.FastFourierTransform
open Fourier.FastFourierTransformWanted


/--
[dftSum_mod](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Fourier/FastFourierTransform.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {ω : ℂ}
-- given
  (h_ω : ω ^ n = 1)
  (f : ℕ → ℂ)
  (K : ℕ) :
-- imply
  dftSum n ω f K = dftSum n ω f (K % n) := by
-- proof
  apply dftSum_mod (n := n) (ω := ω) h_ω f K


-- created on 2026-10-10
-- updated on 2026-12-16
