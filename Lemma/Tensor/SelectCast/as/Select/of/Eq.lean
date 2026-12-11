import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.Data.Tensor.Select


/--
attribute generated:
- [path](?lemma=Tensor.SelectCast.as.Select.of.Eq)
- [cast](?lemma=Tensor.SelectCast.eq.Cast_Select.of.Eq)
-/
@[path, cast]
private lemma main
  {d : Fin s.length}
-- given
  (h_s : s = s')
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).select ⟨d, by grind⟩ ⟨i, by aesop⟩ ≃ X.select d i := by
-- proof
  aesop

@[path, cast]
private lemma ndarray
  {d : Fin s.length}
-- given
  (h_s : s = s')
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (cast (congrArg (NDArray α) h_s) X).select ⟨d, by grind⟩ ⟨i, by aesop⟩ ≃ X.select d i := by
-- proof
  aesop


-- created on 2025-10-05
-- updated on 2026-12-11
