import Initialize.Tactic.Attr.Basic
import Lemma.Matrix.CastCongrArg₂Fun_Pow.eq.Reindex_FinCongr.Eq.Eq
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


/-- Casting only the row dimension of a `Fin`-matrix is reindexing that axis by `finCongr`. -/
@[path]
private lemma main
  {m m' n : ℕ}
-- given
  (h_m : m = m')
  (A : α ^ [m, n]) :
-- imply
  cast (congrArg (fun a => α ^ [a, n]) h_m) A =
    Matrix.reindex (finCongr h_m) (Equiv.refl (Fin n)) A := by
-- proof
  subst h_m
  exact CastCongrArg₂Fun_Pow.eq.Reindex_FinCongr.Eq.Eq rfl rfl A


-- created on 2026-12-14
