import Structure.Data.Tensor.Defs
import Lemma.Bool.SEq.is.Eq
open Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.SEq.is.SEqDataS.of.Eq)
- [comm](?lemma=Tensor.SEqDataS.is.SEq.of.Eq)
- [mp](?lemma=Tensor.SEqDataS.of.SEq.Eq)
- [mpr](?lemma=Tensor.SEq.of.SEqDataS.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_s : s = s') :
-- imply
  A ≃ B ↔ A.data ≃ B.data := by
-- proof
  subst h_s
  repeat rw [SEq.is.Eq]
  cases A
  cases B
  simp

@[path, comm, mp, mpr]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_s : s = s') :
-- imply
  A ≃ B ↔ SEq (Vector := fun k => Fin k → α) A.data B.data := by
-- proof
  subst h_s
  repeat rw [SEq.is.Eq]
  cases A
  cases B
  simp


-- created on 2025-06-29
-- updated on 2026-12-15
