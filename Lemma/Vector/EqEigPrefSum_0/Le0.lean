import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.InnerProductSpace.KyFan
open InnerProductSpace.KyFanWanted


/--
[KyFan](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/KyFan.lean)
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (h₀ : n ≥ 0)
  (f : Fin n → ℝ) :
-- imply
  eigPrefSum f 0 h₀ = 0 := by
-- proof
  apply InnerProductSpace.KyFanWanted.eigPrefSum_zero f h₀


-- created on 2026-10-24
-- updated on 2026-12-19
