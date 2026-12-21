module
public import Def.NumberTheory.RothAuxiliary.Part7
open MathlibExt.NumberTheory.RothAuxiliary


/--
[rothRidoutAuxMatrix_old_row](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {α γ : ℝ}
  {r : Fin m → ℕ}
-- given
  (i : RothLowIndex r γ)
  (k : Fin (rothIntegralPolynomial α).natDegree)
  (j : RothBox r) :
-- imply
  rothRidoutAuxMatrix α r γ (i, k.castSucc.castSucc) j =
    rothAuxMatrix α r γ (i, k) j := by
-- proof
  simp [rothRidoutAuxMatrix]


-- created on 2026-10-21
-- updated on 2026-12-21
