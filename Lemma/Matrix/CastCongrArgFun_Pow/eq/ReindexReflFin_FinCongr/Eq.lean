import Initialize.Tactic.Attr.Basic
import Lemma.Matrix.CastCongrArg₂Fun_Pow.eq.Reindex_FinCongr.Eq.Eq
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


/-- Casting only the column dimension of a `Fin`-matrix is reindexing that axis by `finCongr`. -/
@[path]
private lemma main
  {m n n' : ℕ}
-- given
  (h_n : n = n')
  (A : α ^ [m, n]) :
-- imply
  cast (congrArg (fun b => α ^ [m, b]) h_n) A =
    Matrix.reindex (Equiv.refl (Fin m)) (finCongr h_n) A := by
-- proof
  subst h_n
  exact CastCongrArg₂Fun_Pow.eq.Reindex_FinCongr.Eq.Eq rfl rfl A


-- created on 2026-12-14
