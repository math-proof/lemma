import Lemma.Nat.Gt.is.Ge.et.Ne
import Lemma.Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal
import Lemma.Hyperreal.GeStdPart_0.Ge_0
open Hyperreal Nat ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h₀ : ¬x → 0)
  (h₁ : ¬x → ∞)
  (h_x : x > 0) :
-- imply
  stdPart x > 0 := by
-- proof
  apply Gt.of.Ge.et.Ne
  .
    apply GeStdPart_0.Ge_0 (by linarith) (x := x)
  .
    apply NeSt_0.of.NotInfinite.NotInfinitesimal ⟨h₁, h₀⟩


-- created on 2025-12-18
-- updated on 2027-01-01
