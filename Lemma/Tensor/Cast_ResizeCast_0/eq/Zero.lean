import Lemma.Tensor.EqCast_0'0.of.Eq
import Lemma.Tensor.Resize0.eq.Zero
open Tensor


@[path]
private lemma main
  [Zero α]
  {s₁ s₂ s₃ : List ℕ}
  {d : Fin s₂.length} {n : ℕ}
-- given
  (h₀ : Tensor α s₁ = Tensor α s₂) (h₁ : s₁ = s₂)
  (h₂ : Tensor α (s₂.set d n) = Tensor α s₃) (h₃ : s₂.set d n = s₃) :
-- imply
  cast h₂ ((cast h₀ (0 : Tensor α s₁)).resize d n) = 0 :=
-- proof
  (congrArg (fun t => cast h₂ (t.resize d n)) (EqCast_0'0.of.Eq h₁)).trans
    ((congrArg (cast h₂) (Resize0.eq.Zero d n)).trans (EqCast_0'0.of.Eq h₃))

@[path]
private lemma ndarray
  [Zero α]
  {s₁ s₂ s₃ : List ℕ}
  {d : Fin s₂.length} {n : ℕ}
-- given
  (h₀ : NDArray α s₁ = NDArray α s₂) (h₁ : s₁ = s₂)
  (h₂ : NDArray α (s₂.set d n) = NDArray α s₃) (h₃ : s₂.set d n = s₃) :
-- imply
  cast h₂ ((cast h₀ (0 : NDArray α s₁)).resize d n) = 0 :=
-- proof
  (congrArg (fun t => cast h₂ (t.resize d n)) (EqCast_0'0.of.Eq.ndarray h₁)).trans
    ((congrArg (cast h₂) (Resize0.eq.Zero.ndarray d n)).trans (EqCast_0'0.of.Eq.ndarray h₃))


-- created on 2026-09-16
-- updated on 2026-12-14
