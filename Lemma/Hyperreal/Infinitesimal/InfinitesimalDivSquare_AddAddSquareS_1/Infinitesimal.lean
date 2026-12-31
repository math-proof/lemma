import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfinitesimalDiv
import Lemma.Hyperreal.InfinitesimalSub.Infinitesimal.Infinitesimal
import Lemma.Hyperreal.NotInfiniteAddAddSquareS_1.InfinitesimalDivSquare_AddAddSquareS_1.Infinitesimal
open Hyperreal


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : ((a - b)² / (a² + b² + 1)) → 0)
  (h_a : a → 0) :
-- imply
  b → 0 := by
-- proof
  have : NeZero (a² + b² + 1) := ⟨by nlinarith⟩
  have h_not_finite := NotInfiniteAddAddSquareS_1.InfinitesimalDivSquare_AddAddSquareS_1.Infinitesimal h_a h
  have := NotInfinitesimalDiv.NotInfinitesimal.NotInfinite h_not_finite h
  have := Infinitesimal.of.InfinitesimalPow this
  have h_b := InfinitesimalSub.Infinitesimal.Infinitesimal h_a this
  simp at h_b
  assumption


-- created on 2025-12-20
-- updated on 2026-12-31
