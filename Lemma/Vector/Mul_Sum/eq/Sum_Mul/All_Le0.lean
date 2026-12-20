import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Theorem.Analysis.Misc.RealERealENNReal


/--
[mul_finset_sum_of_nonneg](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Real-EReal-ENNReal.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {c : EReal}
  {f : Fin n → EReal}
-- given
  (h : ∀ i : Fin n, f[i] ≥ 0) :
-- imply
  c * (∑ i : Fin n, f[i]) = ∑ i : Fin n, c * f[i] :=
-- proof
  c.mul_finset_sum_of_nonneg n f h


-- created on 2026-10-20
-- updated on 2026-12-20
