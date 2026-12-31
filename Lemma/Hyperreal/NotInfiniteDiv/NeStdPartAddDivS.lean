import Lemma.Hyperreal.EqStdPart_0
import Lemma.Hyperreal.Infinite.is.InfiniteAdd.NotInfinite
import Lemma.Hyperreal.InfinitesimalDiv.InfiniteDiv
import Lemma.Hyperreal.NotInfinite.Infinitesimal
open Hyperreal Nat ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : stdPart (a / b + b / a) ≠ 0) :
-- imply
  ¬(a / b) → ∞ := by
-- proof
  by_contra h_inf
  have h_eps := InfinitesimalDiv.InfiniteDiv h_inf
  have h_inf := InfiniteAdd.Infinite.NotInfinite (NotInfinite.Infinitesimal h_eps) h_inf
  have h_st := EqStdPart_0 h_inf
  rw [Add.comm] at h_st
  contradiction


-- created on 2025-12-20
-- updated on 2027-01-01
