import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.NormedSpace.Pitt.Part2
import Notation.Analysis.Real.Numbers


/--
[Pitt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/Pitt.lean)
-/
@[path]
private lemma main
  [RCLike 𝕜]
  {p q : ℝ₊} [Fact (p ≥ 1)] [Fact (q ≥ 1)]
-- given
  (h_q : q < p)
  (h_p : p < ⊤)
  (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) q) :
-- imply
  IsCompactOperator T := by
-- proof
  apply FunctionalAnalysis.PittWanted.pitt p q h_q h_p T


-- created on 2026-10-10
-- updated on 2026-12-17
