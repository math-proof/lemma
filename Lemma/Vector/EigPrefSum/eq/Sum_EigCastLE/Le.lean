import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.InnerProductSpace.KyFan
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open InnerProductSpace.KyFanWanted


/--
[KyFan](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/KyFan.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
-- given
  (h₀ : k ≤ n)
  (f : Fin n → ℝ) :
-- imply
  eigPrefSum f k h₀ = ∑ i : Fin k, f[i.castLE h₀] := by
-- proof
  apply InnerProductSpace.KyFanWanted.eigPrefSum_eq_sum f k h₀


-- created on 2026-10-24
-- updated on 2026-12-19
