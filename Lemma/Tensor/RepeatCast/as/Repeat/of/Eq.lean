import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.Tensor.Tensor_Set.Nat.FinLength


/--
attribute generated:
- [path](?lemma=Tensor.RepeatCast.as.Repeat.of.Eq)
- [cast](?lemma=Tensor.RepeatCast.eq.Cast_Repeat.of.Eq)
-/
@[path, cast]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  (cast (congrArg (Tensor α) h) X).repeat ⟨d, by simp [← h]⟩ n ≃ X.repeat d n := by
-- proof
  subst h
  rfl

@[path, cast]
private lemma ndarray
-- given
  (h : s = s')
  (X : NDArray α s)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  (cast (congrArg (NDArray α) h) X).repeat ⟨d, by simp [← h]⟩ n ≃ X.repeat d n := by
-- proof
  subst h
  rfl


-- created on 2025-10-10
-- updated on 2026-12-11
