import Lemma.Fin.Any_In_BraceCastAdd__NatAdd
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Lemma.Real.Sum.eq.Add_Sum
import Lemma.Matrix.MulT_RotaryOn.eq.RotaryOn__Sub.of.All_EqSum__Add.All_OrAnyS_Eq.All_Ne.Injective.Injective
open Fin Matrix Real
open scoped Matrix


private lemma surj
  {d : ℕ} :
-- imply
  ∀ i : Fin (d + d), (∃ t, Fin.castAdd d t = i) ∨ ∃ t, Fin.natAdd d t = i := by
-- proof
  intro i
  obtain ⟨t, ht⟩ := Any_In_BraceCastAdd__NatAdd i
  obtain (h1 | h2) : (Fin.castAdd d t = i) ∨ (Fin.natAdd d t = i) := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm] using ht
  ·
    exact Or.inl ⟨t, h1⟩
  ·
    exact Or.inr ⟨t, h2⟩

/-- Left-transposing a half-plane rotation multiplies the angles:
`(R α)ᵀ * R β = R (β - α)`. See also the interleaved counterpart
`Matrix.MulT_Rotary'.eq.Rotary'__Sub`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  (α.rotary)ᵀ * β.rotary = (β - α).rotary := by
-- proof
  simpa [Function.rotary] using
    MulT_RotaryOn.eq.RotaryOn__Sub.of.All_EqSum__Add.All_OrAnyS_Eq.All_Ne.Injective.Injective
      (Fin.castAdd_injective d d) (InjectiveNatAdd d) CastAdd.ne.NatAdd surj (Sum.eq.Add_Sum (d := d)) α β


-- created on 2026-11-28
-- updated on 2026-12-11
