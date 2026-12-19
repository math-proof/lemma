import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.InnerProductSpace.KyFan
open InnerProductSpace.KyFanWanted


/--
[KyFan](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/KyFan.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
-- given
  (h₀ : k + 1 ≤ n)
  (f : Fin n → ℝ) :
-- imply
  eigPrefSum f (k + 1) h₀ = eigPrefSum f k (Nat.le_of_succ_le h₀) + f ⟨k, h₀⟩ := by
-- proof
  apply InnerProductSpace.KyFanWanted.eigPrefSum_succ f k h₀


-- created on 2026-10-24
-- updated on 2026-12-19
