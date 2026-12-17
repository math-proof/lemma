import Lemma.Bool.BFn_Ite.is.Imp.Imp
import Lemma.Bool.ImpEq.is.ImpEq
import Lemma.Bool.Ne.is.NotEq
import Lemma.Complex.Arg.eq.IteGeIm_0ArccosDivRe_Norm_Neg.Ne_0
open Bool Complex


@[path]
private lemma main
  {z : ℂ} :
-- imply
  arg z =
    if z = 0 then
      0
    else if im z ≥ 0 then
      arccos (re z / ‖z‖)
    else
      -arccos (re z / ‖z‖) := by
-- proof
  rw [BFn_Ite.is.Imp.Imp (R := Eq)]
  constructor
  rw [ImpEq.is.ImpEq.subst (p := fun z => arg z = 0)]
  simp
  rw [NotEq.is.Ne]
  intro h_ne
  apply Arg.eq.IteGeIm_0ArccosDivRe_Norm_Neg.Ne_0 h_ne


-- created on 2025-01-05
-- updated on 2026-12-17
