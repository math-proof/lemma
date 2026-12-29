import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
Transposing a dilated band swaps the lower and upper reaches when the step divides their sum:
the two shifted offsets differ by `l + u`.
-/
@[path]
private lemma main
  [Zero α]
  {m n d l u : ℕ}
-- given
  (h : (d : ℤ) ∣ (l + u : ℤ))
  (X : α ^ (m × n)) :
-- imply
  (X.band_part l u d)ᵀ = Xᵀ.band_part u l d := by
-- proof
  ext i j
  simp only [Matrix.transpose_apply, BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  ·
    rintro ⟨hl, hu, hdvd⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      omega
    ·
      omega
    ·
      have : (j : ℤ) - (i : ℤ) + u = (l + u : ℤ) - ((i : ℤ) - (j : ℤ) + l) := by
        push_cast
        ring
      rw [this]
      exact Int.dvd_sub h hdvd
  ·
    rintro ⟨hl, hu, hdvd⟩
    refine ⟨?_, ?_, ?_⟩
    ·
      omega
    ·
      omega
    ·
      have : (i : ℤ) - (j : ℤ) + l = (l + u : ℤ) - ((j : ℤ) - (i : ℤ) + u) := by
        push_cast
        ring
      rw [this]
      exact Int.dvd_sub h hdvd


-- created on 2026-12-09
-- updated on 2026-12-25
