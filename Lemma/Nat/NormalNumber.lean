module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NormalNumber
open Real Filter MetaMathlibExt.NormalNumber


/--
[IsNormalInBase.isSimplyNormalInBase](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NormalNumber.lean)
-/
@[path]
private lemma main
  {b : ℕ}
  {x : ℝ}
-- given
  (h : IsNormalInBase b x) :
-- imply
  IsSimplyNormalInBase b x := by
-- proof
  intro d hd
  simpa [Fin.forall_fin_one] using h 1 (fun _ => d) (fun _ => hd)


-- created on 2026-10-20
-- updated on 2026-12-10
