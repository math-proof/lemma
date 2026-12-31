import Lemma.Hyperreal.Imp_NegInfty.is.Imp_NegInfty
import Lemma.Hyperreal.Imp_PlusInfty.is.Imp_PlusInfty
open Hyperreal


private lemma mp
  {a b : ℝ*}
-- given
  (h : a ≈ b)
  (h_a : a → ∞):
-- imply
  b → ∞ := by
-- proof
  obtain h_a | h_a := InfinitePos.ou.InfiniteNeg.of.Infinite h_a
  .
    apply Infinite.of.InfinitePos.ou.InfiniteNeg
    left
    exact Imp_PlusInfty.of.Imp_PlusInfty h h_a
  .
    apply Infinite.of.InfinitePos.ou.InfiniteNeg
    right
    exact Imp_NegInfty.of.Imp_NegInfty h h_a

/--
attribute generated:
- [path](?lemma=Hyperreal.Imp_Infty.is.Imp_Infty)
- [mp](?lemma=Hyperreal.Imp_Infty.of.Imp_Infty)
- [mp.mt](?lemma=Hyperreal.NotImp_Infty.of.NotImp_Infty)
-/
@[path, mp, mp.mt]
private lemma main
  {a b : ℝ*}
-- given
  (h : a ≈ b) :
-- imply
  a → ∞ ↔ b → ∞ :=
-- proof
  ⟨mp h, mp h.symm⟩


-- created on 2025-12-27
-- updated on 2026-12-31
