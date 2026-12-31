import Lemma.Nat.Lt.is.Le.et.Ne
import Lemma.Hyperreal.LeStdPart_0.Le_0
import Lemma.Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal
open Hyperreal Nat ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h₀ : ¬x → 0)
  (h₁ : ¬x → ∞)
  (h_x : x < 0) :
-- imply
  stdPart x < 0 := by
-- proof
  apply Lt.of.Le.Ne
  ·
    apply LeStdPart_0.Le_0 (by linarith) (x := x)
  ·
    apply NeSt_0.of.NotInfinite.NotInfinitesimal ⟨h₁, h₀⟩


-- created on 2025-12-18
