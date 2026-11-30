module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.Ramanujan.Part1Ch7Entry10ZetaSide
open MathlibExt.Analysis.Ramanujan.Part1Ch7 Entry10Zeta4
public section


/--
[meromorphicOn_chapter7Entry10ZetaSide](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry10ZetaSide.lean)
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (hn : n > 0) :
-- imply
  MeromorphicOn (chapter7Entry10ZetaSide n) Set.univ := by
-- proof
  have hpow : AnalyticOnNhd ℂ (fun r : ℂ => Complex.cpow (n : ℂ) (r + 1)) Set.univ :=
    fun r _ => ((differentiable_id.add_const 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))).analyticAt r
  exact (analyticOnNhd_const.sub hpow).meromorphicOn.mul
    (meromorphicOn_riemannZeta.comp_analyticOnNhd analyticOnNhd_id.neg (Set.mapsTo_univ _ _))


lemma MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry10Zeta4.meromorphicOn_chapter7Entry10ZetaSide
  {n : ℕ}
-- given
  (hn : n > 0) :
-- imply
  MeromorphicOn (chapter7Entry10ZetaSide n) Set.univ :=
-- proof
  main hn


-- created on 2026-10-20
-- updated on 2026-10-26
