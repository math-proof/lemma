import Lemma.Int.Le0Mul.is.AndGeS_0.ou.AndLeS_0
open Int


@[path]
private lemma main
  [Semiring α]
  [LinearOrder α]
  [ExistsAddOfLE α]
  [MulPosStrictMono α]
  [PosMulStrictMono α]
  [AddLeftReflectLE α]
  [AddLeftMono α]
  {a b : α}
-- given
  (h₀ : a ≤ 0)
  (h₁ : b ≤ 0) :
-- imply
  0 ≤ a * b :=
-- proof
  Le0Mul.is.AndGeS_0.ou.AndLeS_0.mpr (.inr ⟨h₀, h₁⟩)


-- created on 2025-03-23
-- updated on 2026-12-31
