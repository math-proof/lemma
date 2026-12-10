import Lemma.Matrix.MulRotary_Append.eq.AddMulSAppend
import Mathlib.Data.Fin.Tuple.Basic
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 400000


/-- Applying the half-split rotary matrix to a vector rotates the two halves against
each other: the first half mixes with the negated second half through `sin θ`, and the
second half mixes with the first half. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (x : Fin (d + d) → ℝ) :
-- imply
  θ.rotary *ᵥ x =
    x * (Fin.append θ θ).cos +
      Fin.append (fun a : Fin d => -x[a.natAdd d]) (fun a : Fin d => x[a.castAdd d]) *
        (Fin.append θ θ).sin := by
-- proof
  have hx : x = Fin.append (fun a : Fin d => x[a.castAdd d]) (fun a : Fin d => x[a.natAdd d]) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left, GetElem.fin.comm x]
    · simp only [Fin.append_right, GetElem.fin.comm x]
  have h := MulRotary_Append.eq.AddMulSAppend θ (fun a : Fin d => x[a.castAdd d])
    (fun a : Fin d => x[a.natAdd d])
  rw [← hx] at h
  apply h


-- created on 2023-06-06
-- updated on 2026-12-10
