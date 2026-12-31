import Lemma.Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal
import Lemma.Hyperreal.InfiniteMul.NotInfinitesimal.Infinite
import Lemma.Hyperreal.Infinitesimal.is.InfiniteInv
open Hyperreal Rat ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.EqStdPartDiv.NotInfinitesimal.Infinitesimal)
- [mt 1](?lemma=Hyperreal.Infinitesimal.NeStdPartDiv.Infinitesimal)
the hypotheses are arranged in the constructor order of division a / b
-/
@[path, mt 1]
private lemma main
  {a : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : b → 0) :
-- imply
  stdPart (a / b) = 0 := by
-- proof
  if h_b_0 : b = 0 then
    subst h_b_0
    simp
  else
    apply EqSt_0.of.Infinite.ou.Infinitesimal
    left
    have : NeZero b := ⟨h_b_0⟩
    have h_inf := InfiniteInv.of.Infinitesimal h_b
    rw [Div.eq.Mul_Inv]
    apply InfiniteMul.NotInfinitesimal.Infinite h_a h_inf


-- created on 2025-12-20
