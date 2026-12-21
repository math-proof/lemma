module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Def.NumberTheory.RothAuxiliary.Part7
open MathlibExt.NumberTheory.RothAuxiliary


/--
[rothTermDegree_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
-- given
  (i j : RothBox r) :
-- imply
  rothTermDegree i j ≤ ∑ h : Fin m, r[h] := by
-- proof
  unfold rothTermDegree
  gcongr with h
  exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (j h).isLt)


-- created on 2026-10-21
-- updated on 2026-12-21
